module

public import IsospectralG3.Surface
public import IsospectralCore.Betti
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Signature
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus

/-!
# The genus

A quotient of the common cover by a freely acting subgroup of index `48` has area
`48 · 2π / 12 = 8π`, hence genus three, and its first rational Betti number is six.
-/

@[expose] public section

noncomputable section

namespace IsospectralG3

open IsospectralCore

open CategoryTheory AlgebraicTopology MulAction TauCeti UpperHalfPlane MeasureTheory Module
open scoped Manifold ContDiff MatrixGroups

theorem covolume_T : covolume T ℍ = ENNReal.ofReal (2 * Real.pi * (1 / 12)) := by
  refine (UpperHalfPlane.ConvexPolygon.covolume_triangleGroup mdl.h0 mdl.h1 mdl.h2).trans ?_
  congr 2
  simp only [o2, o4, o6, TriangleOrder.reciprocal_elliptic]
  norm_num

variable (K : Subgroup (T ⧸ N)) [IsCancelSMul K M]

/-- **The first Betti number of an index-`48` quotient is six.** -/
theorem finrank_H1 (hK : K.index = 48) : finrank ℚ (H1 (S K)) = 6 := by
  have hfin : (Γ K).FiniteIndex := inferInstance
  have hcof : (up (Γ K)).IsCofinite :=
    (Subgroup.isCofinite_iff_isCofinite_and_finiteIndex (up_le (Γ K))).2
      ⟨isCofinite_T, inferInstance⟩
  have hcomp := compact_up (Γ K)
  have hcusp : IsEmpty (up (Γ K)).CuspOrbit :=
    (Subgroup.compactSpace_quotient_iff_isCofinite_and_isEmpty_cuspOrbit.1 hcomp).2
  have hfree := free_up K
  have hcw := hcof.finiteCWType_compactifiedQuotient
  have hell : (up (Γ K)).ellipticOrbits = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Quotient.inductionOn with | h z => ?_
    refine ((up (Γ K)).quotientMk_mem_ellipticOrbits_iff z).1 he ?_
    rw [mem_freeLocus, Subgroup.eq_bot_iff_forall]
    intro g hg
    exact IsCancelSMul.right_cancel _ _ z ((mem_stabilizer_iff.1 hg).trans (one_smul _ z).symm)
  have hidx : ((up (Γ K)).subgroupOf T).index = 48 := by
    rw [subgroupOf_up, ← hK]
    exact Subgroup.index_comap_of_surjective K (QuotientGroup.mk'_surjective N)
  have hcov := covolume_eq_index_mul_covolume (α := ℍ) (μ := volume) (up_le (Γ K))
  rw [hidx, covolume_T, hcof.covolume_eq_two_pi_mul_signature, hell, finsum_mem_empty,
    Nat.card_of_isEmpty] at hcov
  have hpos := hcof.two_mul_genus_compactifiedQuotient_sub_two_add_pos
  rw [hell, finsum_mem_empty, Nat.card_of_isEmpty] at hpos
  have hg : RiemannSurface.genus (up (Γ K)).CompactifiedQuotient = 3 := by
    have h48 : ((48 : ℕ) : ENNReal) = ENNReal.ofReal 48 := by norm_num
    rw [h48, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_eq_ofReal_iff
      (mul_pos Real.two_pi_pos hpos).le (by positivity)] at hcov
    have h2 := mul_left_cancel₀ Real.two_pi_pos.ne' (hcov.trans
      (show _ = 2 * Real.pi * 4 by ring))
    have : (RiemannSurface.genus (up (Γ K)).CompactifiedQuotient : ℝ) = 3 := by
      push_cast at h2; linarith
    exact_mod_cast this
  have := hcof.compactSpace_compactifiedQuotient
  have o := complexHomologicalOrientation (up (Γ K)).CompactifiedQuotient
  have hb := o.two_mul_genus_eq_finrank_singularHomology_one Complex.finrank_real_complex
  rw [hg] at hb
  rw [finrank_H1_congr ((homeo K).symm.trans
    (Subgroup.CompactifiedQuotient.ofQuotientBiholomorph (Γ := up (Γ K))).toHomeomorph)]
  exact hb.symm

/-- **Genus three.** -/
theorem genus_eq_three (hK : K.index = 48) : surfaceGenus (S K) = 3 := by
  rw [surfaceGenus_def]
  exact congrArg (· / 2) (finrank_H1 K hK)

/-- **Orientability.** -/
theorem orientable : Nonempty (HomologicalOrientation (S K) ℂ 2) := by
  have hcomp := compact_up (Γ K)
  have hcof : (up (Γ K)).IsCofinite :=
    (Subgroup.compactSpace_quotient_iff_isCofinite_and_isEmpty_cuspOrbit.1 hcomp).1
  have hcusp : IsEmpty (up (Γ K)).CuspOrbit :=
    (Subgroup.compactSpace_quotient_iff_isCofinite_and_isEmpty_cuspOrbit.1 hcomp).2
  exact ⟨(complexHomologicalOrientation (up (Γ K)).CompactifiedQuotient).comap
    ((homeo K).symm.trans (Subgroup.CompactifiedQuotient.ofQuotientBiholomorph
      (Γ := up (Γ K))).toHomeomorph).isOpenEmbedding⟩

end IsospectralG3
