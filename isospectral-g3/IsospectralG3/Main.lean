module

public import IsospectralCore.HyperbolicSurface
public import IsospectralG3.Pair
public import IsospectralG3.Genus

/-!
# Isospectral, non-isometric hyperbolic surfaces of genus three

The main theorem of this development.
-/

@[expose] public section

noncomputable section

namespace IsospectralG3

open IsospectralCore

open Bundle TauCeti UpperHalfPlane Module
open scoped Manifold ContDiff

/-- The quotient of the common cover by a freely acting subgroup, as a closed hyperbolic surface. -/
def surf (K : Subgroup (T ⧸ N)) [IsCancelSMul K M] : ClosedHyperbolicSurface where
  carrier := S K
  orientable := orientable K
  metric := gS K
  hyperbolic := ⟨prK K, prK_cov K, prK_isom K⟩

/-- **There are two closed hyperbolic surfaces of genus three which are isospectral and not
isometric.** -/
theorem exists_isospectral_not_isometric_genus_three :
    ∃ X Y : ClosedHyperbolicSurface, surfaceGenus X = 3 ∧ surfaceGenus Y = 3 ∧
      X.Isospectral Y ∧ ¬ X.Isometric Y :=
  ⟨surf KA, surf KE, genus_eq_three KA index_KA, genus_eq_three KE index_KE,
    ⟨spectrum_eq, fun μ => almostConjugate.nonempty_linearEquiv_ker_subScalar_negLaplacian Q_isom
      (mkK_isom KA) (mkK_isom KE) μ⟩,
    fun ⟨F⟩ => not_isometric.false F.symm⟩

end IsospectralG3
