module

public import IsospectralG3.Surface
public import IsospectralCore.Lift

/-!
# The two surfaces: equal spectra, and no isometry

`SA` and `SE` are the quotients of the common cover `M` by the stabilizers of a sheet under the two
actions of the finite group `T / N`. Sunada's theorem gives equal spectra. An isometry would lift to
the hyperbolic plane and conjugate one deck group into the other, which `not_conj` excludes.
-/

@[expose] public section

noncomputable section

namespace IsospectralG3

open IsospectralCore

open Bundle Matrix MulAction TauCeti UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups

/-- The first action, of the finite group. -/
def σA : (T ⧸ N) →* Equiv.Perm (Fin 48) := QuotientGroup.lift N ρA fun _ h => (mem_N.1 h).1
/-- The second action, of the finite group. -/
def σE : (T ⧸ N) →* Equiv.Perm (Fin 48) := QuotientGroup.lift N ρE fun _ h => (mem_N.1 h).2

theorem σA_mk (t : T) : σA (t : T ⧸ N) = ρA t := rfl
theorem σE_mk (t : T) : σE (t : T ⧸ N) = ρE t := rfl

/-- The stabilizer of a sheet in the first action. -/
def KA : Subgroup (T ⧸ N) := stab σA 0
/-- The stabilizer of a sheet in the second action. -/
def KE : Subgroup (T ⧸ N) := stab σE 22

theorem free_of {σ : (T ⧸ N) →* Equiv.Perm (Fin 48)} {ρ : T →* Equiv.Perm (Fin 48)}
    (h : ∀ t : T, σ (t : T ⧸ N) = ρ t) (hN : ∀ t ∈ N, ρ t = 1)
    (hf : ∀ (t : T) (z : ℍ), t • z = z → ∀ i, ρ t i = i → t = 1) (i : Fin 48) :
    IsCancelSMul (stab σ i) M := isCancelSMul_of fun ⟨q, hq⟩ x e => by
  induction q using QuotientGroup.induction_on with | H t => ?_
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨⟨n, hn⟩, e⟩ := Quotient.exact (show πM (t • z) = πM z from e)
  have e : n • z = t • z := e
  have hi : ρ t i = i := by rw [← h]; exact hq
  have h1 : n⁻¹ * t = 1 := hf _ z (by rw [mul_smul, ← e, inv_smul_smul]) i (by
    rw [map_mul, hN _ (N.inv_mem hn), one_mul, hi])
  have h2 : t = n := (inv_mul_eq_one.1 h1).symm
  apply Subtype.ext
  exact (QuotientGroup.eq_one_iff t).2 (h2 ▸ hn)

instance : IsCancelSMul KA M := free_of σA_mk (fun _ h => (mem_N.1 h).1) free_ρA 0
instance : IsCancelSMul KE M := free_of σE_mk (fun _ h => (mem_N.1 h).2) free_ρE 22

/-- The first surface. -/
abbrev SA : Type := S KA
/-- The second surface. -/
abbrev SE : Type := S KE

theorem trans_σA (j : Fin 48) : ∃ q, σA q 0 = j := by
  obtain ⟨g, hg⟩ := trans_A ρA_table j
  exact ⟨(φ g : T), hg⟩

theorem trans_σE (j : Fin 48) : ∃ q, σE q 22 = j := by
  obtain ⟨g, hg⟩ := trans_E ρE_table j
  obtain ⟨h, hh⟩ := trans_E ρE_table 22
  refine ⟨(φ g : T) * ((φ h : T) : T ⧸ N)⁻¹, ?_⟩
  have hh : σE ((φ h : T) : T ⧸ N) 0 = 22 := hh
  rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.2 hh.symm]
  exact hg

theorem almostConjugate : KA.AlmostConjugate KE :=
  almostConjugate_stab σA σE 0 22 trans_σA trans_σE fun q => by
    induction q using QuotientGroup.induction_on with | H t => ?_
    obtain ⟨g, rfl⟩ := φ_surj t
    exact gassmann ρA_table ρE_table g

theorem index_KA : KA.index = 48 := index_stab σA 0 trans_σA
theorem index_KE : KE.index = 48 := index_stab σE 22 trans_σE

/-! ### The spectra -/

instance (K : Subgroup (T ⧸ N)) : MeasurableSpace (S K) := borel _
instance (K : Subgroup (T ⧸ N)) : BorelSpace (S K) := ⟨rfl⟩

instance (K : Subgroup (T ⧸ N)) [IsCancelSMul K M] :
    IsContinuousRiemannianBundle ℂ (fun x : S K ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  Bundle.instIsContinuousRiemannianBundle (gS K).toContinuousRiemannianMetric

/-- The self-adjoint Laplacians of the two surfaces have the same spectrum. -/
theorem spectrum_eq :
    (Manifold.SobolevH1.negLaplacian 𝓘(ℝ, ℂ) SA).spectrum =
      (Manifold.SobolevH1.negLaplacian 𝓘(ℝ, ℂ) SE).spectrum :=
  almostConjugate.spectrum_negLaplacian_eq Q_isom (mkK_isom KA) (mkK_isom KE)

/-- The eigenspaces of the two Laplacians have the same dimensions. -/
theorem multiplicity_eq (μ : ℝ) :
    Module.finrank ℝ ((Manifold.SobolevH1.negLaplacian 𝓘(ℝ, ℂ) SA).subScalar μ).ker =
      Module.finrank ℝ ((Manifold.SobolevH1.negLaplacian 𝓘(ℝ, ℂ) SE).subScalar μ).ker :=
  almostConjugate.finrank_ker_subScalar_negLaplacian_eq Q_isom (mkK_isom KA) (mkK_isom KE) μ

/-! ### No isometry -/

theorem smul_T (g : G) (z : ℍ) : φ g • z = (cj mdl.k mdl.hk g : GL (Fin 2) ℝ) • z := by
  have h : (φ g : PSL(2, ℝ)) = pr (cj mdl.k mdl.hk g) := mdl.coe_φ g
  change (φ g : PSL(2, ℝ)) • z = _
  rw [h]; rfl

/-- Two matrices, one a conjugate of a determinant-one matrix, with the same action agree up to
sign. -/
theorem eq_or_neg (K : GL (Fin 2) ℝ) (a b : SL(2, ℝ))
    (h : ∀ z : ℍ, K • (a : GL (Fin 2) ℝ) • K⁻¹ • z = (b : GL (Fin 2) ℝ) • z) :
    b.1 = K.1 * a.1 * K.1⁻¹ ∨ b.1 = -(K.1 * a.1 * K.1⁻¹) := by
  have hz : (b : GL (Fin 2) ℝ)⁻¹ * (K * (a : GL (Fin 2) ℝ) * K⁻¹) ∈
      Subgroup.center (GL (Fin 2) ℝ) := by
    rw [← TauCeti.UpperHalfPlane.ker_glToIsom, MonoidHom.mem_ker]
    ext1 z
    rw [TauCeti.UpperHalfPlane.glToIsom_apply, mul_smul, mul_smul, mul_smul, h, inv_smul_smul,
      RiemannianIsometry.one_apply]
  rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hz
  obtain ⟨u, hu⟩ := hz
  have e : K.1 * a.1 * K.1⁻¹ = u • b.1 := by
    have h1 := congrArg ((b : GL (Fin 2) ℝ).1 * ·) hu
    simp only [← Units.val_mul, mul_inv_cancel_left] at h1
    have h2 : ((K * (a : GL (Fin 2) ℝ) * K⁻¹ : GL (Fin 2) ℝ)).1 = K.1 * a.1 * K.1⁻¹ := by
      rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv]; rfl
    rw [← h2, ← h1]
    change b.1 * _ = _
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, mul_smul_comm, mul_one]
  have hK : K.1.det ≠ 0 := K.isUnit.map Matrix.detMonoidHom |>.ne_zero
  have hd := congrArg det e
  rw [det_mul, det_mul, a.2, mul_one, ← det_mul,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hK), det_one, det_smul, b.2] at hd
  have hd' : u ^ 2 = 1 := by simpa using hd.symm
  rcases sq_eq_one_iff.1 hd' with rfl | rfl
  · left; rw [e, one_smul]
  · right; rw [e]; simp

/-- **The two surfaces are not isometric.** -/
theorem not_isometric : IsEmpty (RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) SE SA) := by
  constructor
  intro F
  obtain ⟨c, hc⟩ := exists_lift (prK_isom KA) (prK_isom KE) (prK_cov KA) (prK_cov KE) (prK_surj KA) F
  obtain ⟨K, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective c
  set k := mdl.k
  have hu : IsUnit k.det := isUnit_iff_ne_zero.2 mdl.hk
  have hKu : IsUnit K.1.det := K.isUnit.map Matrix.detMonoidHom
  refine not_conj ρA_table ρD_table ρE_table 0 (k⁻¹ * K.1 * k) (k⁻¹ * K.1⁻¹ * k) ?_ fun g hg => ?_
  · calc k⁻¹ * K.1⁻¹ * k * (k⁻¹ * K.1 * k) = k⁻¹ * (K.1⁻¹ * ((k * k⁻¹) * K.1)) * k := by
          simp only [mul_assoc]
      _ = 1 := by
          rw [mul_nonsing_inv _ hu, one_mul, nonsing_inv_mul _ hKu, mul_one, nonsing_inv_mul _ hu]
  · obtain ⟨δ, hδ, e⟩ := conj_of_lift (Γ := T) (prK_cov KA) (Γ KA) (Γ KE)
      (fun z w h => (prK_eq KA z w).1 h) (fun t ht z => (prK_eq KA _ _).2 ⟨t, ht, rfl⟩)
      (fun t ht z => (prK_eq KE _ _).2 ⟨t, ht, rfl⟩) F _ hc (φ g) hg
    obtain ⟨h, rfl⟩ := φ_surj δ
    refine ⟨h, hδ, ?_⟩
    have := eq_or_neg K (cj mdl.k mdl.hk g) (cj mdl.k mdl.hk h) fun z => by
      have := e z
      rw [smul_T, smul_T] at this
      exact this
    rw [coe_cj, coe_cj] at this
    have key : ∀ m : Matrix (Fin 2) (Fin 2) ℝ, k⁻¹ * (k * m * k⁻¹) * k = m := fun m => by
      calc _ = (k⁻¹ * k) * m * (k⁻¹ * k) := by simp only [mul_assoc]
        _ = m := by rw [nonsing_inv_mul _ hu, one_mul, mul_one]
    have key' : k⁻¹ * (K.1 * (k * mat g * k⁻¹) * K.1⁻¹) * k =
        k⁻¹ * K.1 * k * mat g * (k⁻¹ * K.1⁻¹ * k) := by simp only [mul_assoc]
    rcases this with this | this
    · left
      rw [← key', ← key (mat h)]
      exact congrArg (fun m => k⁻¹ * m * k) this
    · right
      rw [← key', ← key (mat h)]
      refine (congrArg (fun m => k⁻¹ * m * k) this).trans ?_
      simp only [mul_neg, neg_mul]; rfl

end IsospectralG3
