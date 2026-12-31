module

public import IsospectralG3.Free
public import IsospectralCore.FreeAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Isometry
public import TauCeti.Geometry.Manifold.Quotient.Isospectral.Spectrum
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# The common cover and the two surfaces

`N` is the kernel of the two sheet actions of the triangle group `T`, `M = ℍ / N` is a closed
hyperbolic surface on which the finite group `Q = T / N` acts by isometries, and for a subgroup
`K ≤ Q` acting freely, `S K = M / K` is a closed hyperbolic surface.
-/

@[expose] public section

noncomputable section

namespace IsospectralG3

open IsospectralCore

open Bundle Matrix MulAction TauCeti UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups

/-- The kernel of the two sheet actions. -/
def N : Subgroup T := ρA.ker ⊓ ρE.ker

instance : N.Normal := inferInstanceAs (ρA.ker ⊓ ρE.ker).Normal

theorem mem_N {t : T} : t ∈ N ↔ ρA t = 1 ∧ ρE t = 1 := Iff.rfl

instance finite_Q : Finite (T ⧸ N) := by
  let f : T →* Equiv.Perm (Fin 48) × Equiv.Perm (Fin 48) := ρA.prod ρE
  have h : f.ker = N := MonoidHom.ker_prod _ _
  have : f.ker.FiniteIndex := inferInstance
  rw [h] at this
  exact Subgroup.finite_quotient_of_finiteIndex

/-- A subgroup of a group acting properly discontinuously acts so. -/
instance pd_sub (H : Subgroup T) : ProperlyDiscontinuousSMul H ℍ where
  finite_disjoint_inter_image hK hL :=
    Set.Finite.preimage (Subtype.val_injective.injOn)
      (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := T) hK hL)

instance : IsCancelSMul N ℍ := isCancelSMul_of fun t z h => by
  apply Subtype.ext
  exact free_ρA t.1 z h 0 (by rw [(mem_N.1 t.2).1]; rfl)

/-- The closed surface covering both. -/
abbrev M : Type := orbitRel.Quotient N ℍ

/-- The projection to `M`. -/
abbrev πM : ℍ → M := Quotient.mk (orbitRel N ℍ)

theorem smul_isom (t : T) : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (t • · : ℍ → ℍ) := by
  have := (TauCeti.UpperHalfPlane.pslToIsom (t : PSL(2, ℝ))).isLocalRiemannianIsometry
  have e : ⇑(TauCeti.UpperHalfPlane.pslToIsom (t : PSL(2, ℝ))) = (t • · : ℍ → ℍ) :=
    funext fun z => TauCeti.UpperHalfPlane.pslToIsom_apply _ z
  rwa [e] at this

theorem inner_N (a : N) (x : ℍ) (v w : TangentSpace 𝓘(ℝ, ℂ) x) :
    TauCeti.UpperHalfPlane.poincareRiemannianMetric.inner (a • x)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a • ·) x v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a • ·) x w) =
      TauCeti.UpperHalfPlane.poincareRiemannianMetric.inner x v w :=
  (smul_isom a.1).inner_mfderiv x v w

/-- The hyperbolic metric of `M`. -/
def gM : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  TauCeti.UpperHalfPlane.poincareRiemannianMetric.quotient inner_N

instance : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x) := ⟨gM.toRiemannianMetric⟩
instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  Bundle.instIsContMDiffRiemannianBundle gM

theorem πM_isom : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) πM :=
  TauCeti.UpperHalfPlane.poincareRiemannianMetric.isLocalRiemannianIsometry_quotient inner_N

theorem πM_diffeo : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ πM := isLocalDiffeomorph_quotientMk

/-- A subgroup of `T`, as a subgroup of `PSL(2, ℝ)`. -/
def up (H : Subgroup T) : Subgroup PSL(2, ℝ) := H.map T.subtype

theorem up_le (H : Subgroup T) : up H ≤ T := by
  rintro _ ⟨t, -, rfl⟩; exact t.2

instance (H : Subgroup T) : DiscreteTopology (up H) :=
  DiscreteTopology.of_subset (inferInstance : DiscreteTopology T) (up_le H)

theorem subgroupOf_up (H : Subgroup T) : (up H).subgroupOf T = H :=
  Subgroup.comap_map_eq_self_of_injective T.subtype_injective H

instance (H : Subgroup T) [H.FiniteIndex] : (up H).IsFiniteRelIndex T := by
  constructor
  rw [Subgroup.relIndex, subgroupOf_up]
  exact Subgroup.FiniteIndex.index_ne_zero

theorem compact_up (H : Subgroup T) [H.FiniteIndex] : CompactSpace (orbitRel.Quotient (up H) ℍ) := by
  have := compact_T
  exact Subgroup.compactSpace_orbitRel_quotient_of_le (up_le H)

/-- A finite-index subgroup of `T` has compact image under any continuous invariant surjection. -/
theorem compact_of_surj {X : Type*} [TopologicalSpace X] (H : Subgroup T) [H.FiniteIndex]
    (p : ℍ → X) (hp : Continuous p) (hs : Function.Surjective p)
    (hi : ∀ t ∈ H, ∀ z : ℍ, p (t • z) = p z) : CompactSpace X := by
  have := compact_up H
  let f : orbitRel.Quotient (up H) ℍ → X := Quotient.lift p (by
    rintro a b ⟨⟨_, t, ht, rfl⟩, rfl⟩
    exact hi t ht b)
  have hf : Continuous f := hp.quotient_lift _
  have hfs : Function.Surjective f := fun x => by
    obtain ⟨z, rfl⟩ := hs x; exact ⟨Quotient.mk _ z, rfl⟩
  exact hfs.compactSpace hf

instance : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient

theorem πM_smul {t : T} (ht : t ∈ N) (z : ℍ) : πM (t • z) = πM z :=
  Quotient.sound ⟨⟨t, ht⟩, rfl⟩

instance : CompactSpace M :=
  compact_of_surj N πM continuous_quotient_mk' Quotient.mk_surjective fun _ ht z => πM_smul ht z

instance : ContMDiffConstSMul 𝓘(ℝ, ℂ) ∞ (T ⧸ N) M where
  contMDiff_const_smul q := by
    induction q using QuotientGroup.induction_on with | H t => ?_
    refine (πM_diffeo.contMDiff_comp_iff Quotient.mk_surjective le_rfl).1 ?_
    have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (πM ∘ (t • · : ℍ → ℍ)) :=
      πM_diffeo.contMDiff.comp (smul_isom t).contMDiff
    exact h

theorem Q_isom (q : T ⧸ N) : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (q • · : M → M) := by
  induction q using QuotientGroup.induction_on with | H t => ?_
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (((t : T ⧸ N)) • · : M → M) :=
    contMDiff_const_smul (t : T ⧸ N)
  have hc : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (((t : T ⧸ N) • · : M → M) ∘ πM) :=
    πM_isom.comp (smul_isom t)
  have key : ∀ z v, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((t : T ⧸ N) • · : M → M) (πM z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) πM z v) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (((t : T ⧸ N) • · : M → M) ∘ πM) z v := fun z v => by
    rw [mfderiv_comp z (hs.mdifferentiableAt (by simp)) (πM_isom.mdifferentiableAt z)]; rfl
  refine ⟨hs, fun x => ?_, fun x v w => ?_⟩
  · have e : ⇑(Diffeomorph.constSmul (M := M) 𝓘(ℝ, ℂ) ∞ (t : T ⧸ N)) = (((t : T ⧸ N)) • ·) := by
      ext x; simp
    rw [← e]
    exact (Diffeomorph.constSmul (M := M) 𝓘(ℝ, ℂ) ∞ (t : T ⧸ N)).isInvertible_mfderiv (by simp)
  · obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨v, rfl⟩ := πM_isom.mfderiv_surjective z v
    obtain ⟨w, rfl⟩ := πM_isom.mfderiv_surjective z w
    have := hc.inner_mfderiv z v w
    rw [← key, ← key] at this
    exact this.trans (πM_isom.inner_mfderiv z v w).symm

instance : LocallyCompactSpace M := inferInstance

/-! ### The quotient surfaces -/

section Quot

variable (K : Subgroup (T ⧸ N))

theorem inner_K (a : K) (x : M) (v w : TangentSpace 𝓘(ℝ, ℂ) x) :
    gM.inner (a • x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a • ·) x v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a • ·) x w) = gM.inner x v w :=
  (Q_isom a.1).inner_mfderiv x v w

variable [IsCancelSMul K M]

/-- The quotient surface `M / K`. -/
abbrev S (K : Subgroup (T ⧸ N)) : Type := orbitRel.Quotient K M

/-- The hyperbolic metric of `S K`. -/
def gS : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : S K ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  gM.quotient (inner_K K)

instance : RiemannianBundle (fun x : S K ↦ TangentSpace 𝓘(ℝ, ℂ) x) := ⟨(gS K).toRiemannianMetric⟩
instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : S K ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  Bundle.instIsContMDiffRiemannianBundle (gS K)

theorem mkK_isom : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Quotient.mk (orbitRel K M)) :=
  gM.isLocalRiemannianIsometry_quotient (inner_K K)

instance : T2Space (S K) := inferInstance
instance : CompactSpace (S K) := inferInstance
instance : ConnectedSpace (S K) := inferInstance
instance : IsManifold 𝓘(ℝ, ℂ) ∞ (S K) := inferInstance

/-- The projection from the hyperbolic plane. -/
def prK (z : ℍ) : S K := Quotient.mk (orbitRel K M) (πM z)

theorem prK_isom : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (prK K) :=
  (mkK_isom K).comp πM_isom

omit [IsCancelSMul K M] in
theorem prK_surj : Function.Surjective (prK K) :=
  Quotient.mk_surjective.comp Quotient.mk_surjective

/-- The deck group of `S K` in `T`. -/
def Γ : Subgroup T := K.comap (QuotientGroup.mk' N)

omit [IsCancelSMul K M] in
theorem prK_eq (z w : ℍ) : prK K z = prK K w ↔ ∃ t ∈ Γ K, t • w = z := by
  constructor
  · intro h
    obtain ⟨⟨q, hq⟩, e⟩ := Quotient.exact h
    induction q using QuotientGroup.induction_on with | H t => ?_
    obtain ⟨⟨n, hn⟩, e⟩ := Quotient.exact (show πM (t • w) = πM z from e)
    refine ⟨n⁻¹ * t, ?_, ?_⟩
    · change ((n⁻¹ * t : T) : T ⧸ N) ∈ K
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (n⁻¹)).2 (N.inv_mem hn), one_mul]
      exact hq
    · rw [mul_smul, inv_smul_eq_iff]; exact e.symm
  · rintro ⟨t, ht, rfl⟩
    exact Quotient.sound ⟨⟨(t : T ⧸ N), ht⟩, rfl⟩

instance : (Γ K).FiniteIndex := by
  have : K.FiniteIndex := inferInstance
  exact inferInstanceAs (K.comap (QuotientGroup.mk' N)).FiniteIndex

/-- `S K` is the quotient of the hyperbolic plane by its deck group. -/
def homeo : orbitRel.Quotient (up (Γ K)) ℍ ≃ₜ S K := by
  have hq : Topology.IsQuotientMap (prK K) :=
    ((prK_isom K).isLocalHomeomorph).isOpenMap.isQuotientMap (prK_isom K).contMDiff.continuous (prK_surj K)
  have hr : ∀ a b : ℍ, orbitRel (up (Γ K)) ℍ a b ↔ prK K a = prK K b := by
    intro a b
    rw [prK_eq]
    constructor
    · rintro ⟨⟨_, t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨_, t, ht, rfl⟩, rfl⟩
  let e : orbitRel.Quotient (up (Γ K)) ℍ ≃ S K :=
    Equiv.ofBijective (Quotient.lift (prK K) fun a b h => (hr a b).1 h) (by
      constructor
      · intro a b
        refine Quotient.inductionOn₂ a b fun a b h => Quotient.sound ((hr a b).2 h)
      · intro x; obtain ⟨z, rfl⟩ := prK_surj K x; exact ⟨Quotient.mk _ z, rfl⟩)
  exact
    { toEquiv := e
      continuous_toFun := (prK_isom K).contMDiff.continuous.quotient_lift _
      continuous_invFun := by
        rw [hq.continuous_iff]
        have : e.symm ∘ prK K = Quotient.mk (orbitRel (up (Γ K)) ℍ) :=
          funext fun z => e.symm_apply_apply (Quotient.mk _ z)
        change Continuous (e.symm ∘ prK K)
        rw [this]; exact continuous_quotient_mk' }

theorem homeo_mk (z : ℍ) : homeo K (Quotient.mk _ z) = prK K z := rfl

theorem free_up : IsCancelSMul (up (Γ K)) ℍ := isCancelSMul_of fun ⟨_, t, ht, h⟩ z e => by
  subst h
  apply Subtype.ext
  have e : t • z = z := e
  have h1 : (t : T ⧸ N) • πM z = πM z := congrArg πM e
  have h2 : (⟨(t : T ⧸ N), ht⟩ : K) = 1 :=
    IsCancelSMul.right_cancel _ _ (πM z) (h1.trans (one_smul K (πM z)).symm)
  have h3 : t ∈ N := (QuotientGroup.eq_one_iff t).1 (congrArg Subtype.val h2)
  have h4 : (⟨t, h3⟩ : N) = 1 :=
    IsCancelSMul.right_cancel _ _ z ((show (⟨t, h3⟩ : N) • z = z from e).trans (one_smul N z).symm)
  have h5 : t = 1 := congrArg Subtype.val h4
  exact congrArg T.subtype h5

theorem prK_cov : IsCoveringMap (prK K) := by
  have := free_up K
  have h := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (E := ℍ) (G := up (Γ K))).isCoveringMap
  exact h.homeomorph_comp (homeo K)

end Quot

end IsospectralG3
