module

public import IsospectralG3.Action
public import IsospectralG3.Gassmann
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cocompact
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action

/-!
# The triangle group, the two actions, and freeness of the stabilizers

We fix a model of the `(2,4,6)` triangle group `T ≤ PSL(2, ℝ)` and the three permutation actions.
Elements of `T` which fix a point of `ℍ` and a sheet of one of the covers are trivial.
-/

@[expose] public section

namespace IsospectralG3

open IsospectralCore

open Matrix MulAction TauCeti UpperHalfPlane
open scoped MatrixGroups

/-- The chosen model of the triangle group. -/
noncomputable def mdl : Model := Classical.choice nonempty_model

/-- The `(2,4,6)` triangle group in `PSL(2, ℝ)`. -/
noncomputable def T : Subgroup PSL(2, ℝ) := mdl.P.triangleGroup

/-- The projection from `G`. -/
noncomputable def φ : G →* T := mdl.φ

theorem φ_surj : Function.Surjective φ := mdl.surj

/-- The action on the sheets of the first cover. -/
noncomputable def ρA : T →* Equiv.Perm (Fin 48) := (exists_A mdl).choose
theorem ρA_table : IsTable (ρA.comp φ) tabAx tabAy := (exists_A mdl).choose_spec
/-- The action on the sheets of the second cover. -/
noncomputable def ρE : T →* Equiv.Perm (Fin 48) := (exists_E mdl).choose
theorem ρE_table : IsTable (ρE.comp φ) tabEx tabEy := (exists_E mdl).choose_spec
/-- The action on the sheets of the double cover. -/
noncomputable def ρD : T →* Equiv.Perm (Fin 96) := (exists_D mdl).choose
theorem ρD_table : IsTable (ρD.comp φ) tabDx tabDy := (exists_D mdl).choose_spec

theorem isCofinite_T : T.IsCofinite :=
  UpperHalfPlane.ConvexPolygon.isCofinite_triangleGroup mdl.h0 mdl.h1 mdl.h2

instance : DiscreteTopology T := isCofinite_T.discreteTopology

/-- An element of `T` fixing a point of `ℍ` and a sheet is trivial. -/
theorem eq_one_of_fix {ρ : T →* Equiv.Perm (Fin 48)} (hρ : ∀ g, Good (ρ.comp φ) 5 g) (t : T)
    (z : ℍ) (hz : t • z = z) (i : Fin 48) (hi : ρ t i = i) : t = 1 := by
  obtain ⟨g, rfl⟩ := φ_surj t
  have hc : (φ g : PSL(2, ℝ)) = pr (cj mdl.k mdl.hk g) := mdl.coe_φ g
  have hx : φ (gx * gx) = 1 := by
    apply Subtype.ext
    have : (φ (gx * gx) : PSL(2, ℝ)) = pr (cj mdl.k mdl.hk (gx * gx : G)) := mdl.coe_φ _
    rw [this, OneMemClass.coe_one, pr_eq_one, coe_cj]
    right
    have e : ((gx * gx : G) : SL(2, ℝ)).1 = -1 := gx_sq_mat
    rw [e, mul_neg, mul_one, neg_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 mdl.hk)]
  rcases hρ g with h | h | h | h
  · rw [h, map_one]
  · rw [h, hx]
  · exfalso
    have hz' : cj mdl.k mdl.hk g • z = z := by
      have : (φ g : PSL(2, ℝ)) • z = z := hz
      rw [hc] at this; exact this
    have := trace_sq_le_of_fix _ z hz'
    rw [coe_cj, trace_mul_comm, ← mul_assoc,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.2 mdl.hk), one_mul] at this
    have h' : (5 : ℝ) ≤ (mat g).trace ^ 2 := by exact_mod_cast h
    have e : mat g = (g : SL(2, ℝ)).1 := rfl
    rw [e] at h'; linarith
  · exact absurd hi (h i)

theorem free_ρA (t : T) (z : ℍ) (hz : t • z = z) (i : Fin 48) (hi : ρA t i = i) : t = 1 :=
  eq_one_of_fix (free_A ρA_table) t z hz i hi
theorem free_ρE (t : T) (z : ℍ) (hz : t • z = z) (i : Fin 48) (hi : ρE t i = i) : t = 1 :=
  eq_one_of_fix (free_E ρE_table) t z hz i hi

theorem compact_T : CompactSpace (orbitRel.Quotient T ℍ) := by
  rw [Subgroup.compactSpace_quotient_iff_isCofinite_and_isEmpty_cuspOrbit]
  refine ⟨isCofinite_T, ?_⟩
  have h := UpperHalfPlane.ConvexPolygon.natCard_cuspOrbit_triangleGroup mdl.h0 mdl.h1 mdl.h2
  have h' : Nat.card T.CuspOrbit = 0 := by
    refine h.trans ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    fin_cases i <;> simp [o2, o4, o6]
  have := isCofinite_T.compactSpace_compactifiedQuotient
  have := Subgroup.CompactifiedQuotient.finite_cuspOrbit (Γ := T)
  exact (Nat.card_eq_zero.1 h').resolve_right (not_infinite_iff_finite.2 this)

end IsospectralG3
