module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Isometry
public import TauCeti.Geometry.Manifold.Quotient.Isospectral.Spectrum
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
import IsospectralG3.Main

/-!
# Isospectral, non-isometric closed hyperbolic surfaces of genus three (Solution)

Reproduces the exact `Challenge.lean` interface verbatim and discharges
`exists_isospectral_not_isometric_genus_three` from `IsospectralG3.Main`.
-/

@[expose] public section

noncomputable section

namespace IsospectralG3Challenge

open Bundle TauCeti UpperHalfPlane
open scoped Manifold ContDiff

/-- A closed orientable hyperbolic surface: a compact, connected, Hausdorff, homologically
orientable smooth real surface (`C^∞` manifold modeled on `ℂ ≅ ℝ²`) equipped with a smooth
Riemannian metric for which it is covered by the hyperbolic upper half-plane `ℍ` via a local
Riemannian isometry. -/
structure ClosedHyperbolicSurface where
  /-- The underlying topological space. -/
  carrier : Type
  [topology : TopologicalSpace carrier]
  [charted : ChartedSpace ℂ carrier]
  [manifold : IsManifold 𝓘(ℝ, ℂ) ∞ carrier]
  [t2 : T2Space carrier]
  [compact : CompactSpace carrier]
  [connected : ConnectedSpace carrier]
  /-- Existence of a homological orientation in real dimension `2`. -/
  orientable : Nonempty (HomologicalOrientation carrier ℂ 2)
  /-- The smooth Riemannian metric on the tangent bundle. -/
  metric : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : carrier ↦ TangentSpace 𝓘(ℝ, ℂ) x)
  /-- Covering by the hyperbolic plane `ℍ` through a local Riemannian isometry. -/
  hyperbolic : letI : RiemannianBundle (fun x : carrier ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨metric.toRiemannianMetric⟩
    ∃ p : ℍ → carrier, IsCoveringMap p ∧ IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p

namespace ClosedHyperbolicSurface

instance : CoeSort ClosedHyperbolicSurface Type := ⟨carrier⟩

attribute [instance] topology charted manifold t2 compact connected

variable (X : ClosedHyperbolicSurface)

instance : RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) := ⟨X.metric.toRiemannianMetric⟩
instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  Bundle.instIsContMDiffRiemannianBundle X.metric
instance : IsContinuousRiemannianBundle ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  Bundle.instIsContinuousRiemannianBundle X.metric.toContinuousRiemannianMetric
instance : MeasurableSpace X := borel _
instance : BorelSpace X := ⟨rfl⟩

/-- The nonnegative self-adjoint Laplacian `-div grad` on `L²(X)`. -/
abbrev laplacian := Manifold.SobolevH1.negLaplacian 𝓘(ℝ, ℂ) X

/-- The `μ`-eigenspace `ker (Δ⁺ - μ)` of the Laplacian on `L²(X)`. -/
abbrev eigenspace (μ : ℝ) := (X.laplacian.subScalar μ).ker

/-- Two closed hyperbolic surfaces are isospectral if their Laplacians have the same spectrum and
linearly equivalent eigenspaces for every `μ ∈ ℝ` (same eigenvalues with multiplicities). -/
def Isospectral (X Y : ClosedHyperbolicSurface) : Prop :=
  X.laplacian.spectrum = Y.laplacian.spectrum ∧
    ∀ μ : ℝ, Nonempty (X.eigenspace μ ≃ₗ[ℝ] Y.eigenspace μ)

/-- Two closed hyperbolic surfaces are isometric if there is a smooth Riemannian isometry between
them; orientation-reversing diffeomorphisms are allowed. -/
def Isometric (X Y : ClosedHyperbolicSurface) : Prop :=
  Nonempty (RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X Y)

end ClosedHyperbolicSurface

private def ofCore (X : IsospectralCore.ClosedHyperbolicSurface) : ClosedHyperbolicSurface where
  carrier := X.carrier
  topology := X.topology
  charted := X.charted
  manifold := X.manifold
  t2 := X.t2
  compact := X.compact
  connected := X.connected
  orientable := X.orientable
  metric := X.metric
  hyperbolic := X.hyperbolic

/-- **Main theorem.** There exist two closed orientable hyperbolic surfaces of genus `3` which are
isospectral and not isometric (even allowing orientation-reversing isometries). -/
theorem exists_isospectral_not_isometric_genus_three :
    ∃ X Y : ClosedHyperbolicSurface,
      TauCeti.surfaceGenus X = 3 ∧ TauCeti.surfaceGenus Y = 3 ∧
      X.Isospectral Y ∧ ¬ X.Isometric Y := by
  obtain ⟨X, Y, hX, hY, hiso, hni⟩ := IsospectralG3.exists_isospectral_not_isometric_genus_three
  exact ⟨ofCore X, ofCore Y, hX, hY, hiso, hni⟩

end IsospectralG3Challenge
