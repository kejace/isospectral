module

public import IsospectralG3.GassmannData
public import TauCeti.GroupTheory.AlmostConjugate

/-!
# Gassmann equivalence of the two actions

The two permutation actions of degree 48 are intertwined by an integer matrix which is invertible
modulo 53. Hence every element fixes equally many sheets of the two covers, and the stabilizers of
sheets are almost conjugate.
-/

@[expose] public section

namespace IsospectralG3

open IsospectralCore

open Matrix

/-- Entries of the intertwiner. -/
def ent (T : List ℕ) (i j : ℕ) : ℕ := look (T.getD i 0) j

theorem fix_card_eq (n p : ℕ) [Fact p.Prime] (hnp : n < p)
    (a e : Equiv.Perm (Fin n)) (M N : Matrix (Fin n) (Fin n) (ZMod p)) (hMN : M * N = 1)
    (h : ∀ i j, M (a i) (e j) = M i j) :
    (Finset.univ.filter fun i => a i = i).card = (Finset.univ.filter fun i => e i = i).card := by
  have hNM : N * M = 1 := mul_eq_one_comm.1 hMN
  let A : Matrix (Fin n) (Fin n) (ZMod p) := of fun i j => if a i = j then 1 else 0
  let E : Matrix (Fin n) (Fin n) (ZMod p) := of fun i j => if e i = j then 1 else 0
  have comm : A * M = M * E := by
    ext i j
    have h1 : (A * M) i j = M (a i) j := by simp [A, Matrix.mul_apply]
    have h2 : (M * E) i j = M i (e.symm j) := by
      simp only [E, Matrix.mul_apply, of_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (e.symm j)]
      · simp
      · intro b _ hb
        rw [ite_eq_right]; intro hc; exact hb (by rw [← hc]; simp)
      · simp
    rw [h1, h2, ← h i (e.symm j)]; simp
  have tr : A.trace = E.trace := by
    calc A.trace = (A * (M * N)).trace := by rw [hMN, mul_one]
      _ = (M * E * N).trace := by rw [← mul_assoc, comm]
      _ = (N * M * E).trace := by rw [trace_mul_comm, ← mul_assoc]
      _ = E.trace := by rw [hNM, one_mul]
  have cnt : ∀ s : Equiv.Perm (Fin n), (of fun i j => if s i = j then 1 else 0 :
      Matrix (Fin n) (Fin n) (ZMod p)).trace = ((Finset.univ.filter fun i => s i = i).card : ℕ) := by
    intro s
    simp [Matrix.trace, Finset.sum_boole]
  have := (cnt a).symm.trans (tr.trans (cnt e))
  have le : ∀ s : Finset (Fin n), s.card < p := fun s =>
    lt_of_le_of_lt (by simpa using s.card_le_univ) hnp
  rw [ZMod.natCast_eq_natCast_iff] at this
  exact Nat.ModEq.eq_of_lt_of_lt this (le _) (le _)

variable {RA RE : G →* Equiv.Perm (Fin 48)}

/-- **Gassmann equivalence**: every element fixes equally many sheets of the two covers. -/
theorem gassmann (hA : IsTable RA tabAx tabAy) (hE : IsTable RE tabEx tabEy) (g : G) :
    (Finset.univ.filter fun i => RA g i = i).card = (Finset.univ.filter fun i => RE g i = i).card := by
  have ix : ∀ i < 48, ∀ j < 48, ent tabM (look tabAx i) (look tabEx j) = ent tabM i j := by
    decide +kernel
  have iy : ∀ i < 48, ∀ j < 48, ent tabM (look tabAy i) (look tabEy j) = ent tabM i j := by
    decide +kernel
  have inv : ∀ i j, ent tabM (RA g⁻¹ i).val (RE g⁻¹ j).val = ent tabM i.val j.val := by
    refine G_induction (P := fun g => ∀ i j, ent tabM (RA g⁻¹ i).val (RE g⁻¹ j).val =
      ent tabM i.val j.val) ?_ ?_ ?_ g
    · intro i j; simp
    · intro g ih i j
      rw [_root_.mul_inv_rev, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hA.x,
        hE.x, ix _ (Fin.is_lt _) _ (Fin.is_lt _), ih]
    · intro g ih i j
      rw [_root_.mul_inv_rev, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hA.y,
        hE.y, iy _ (Fin.is_lt _) _ (Fin.is_lt _), ih]
  have hMN : ∀ i < 48, ∀ j < 48,
      ((List.range 48).map fun k => ent tabM i k * ent tabN k j).sum % 53 =
        if i = j then 1 else 0 := by decide +kernel
  have : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  refine fix_card_eq 48 53 (by norm_num) (RA g) (RE g)
    (of fun i j => (ent tabM i j : ZMod 53)) (of fun i j => (ent tabN i j : ZMod 53)) ?_ ?_
  · ext i j
    have h := hMN i i.2 j j.2
    have e : ((List.range 48).map fun k => ent tabM i k * ent tabN k j).sum =
        ∑ k : Fin 48, ent tabM i k * ent tabN k j := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ent tabM i k * ent tabN k j) 48]; rfl
    rw [e] at h
    have h' := congrArg (Nat.cast : ℕ → ZMod 53) h
    rw [ZMod.natCast_mod] at h'
    simp only [Matrix.mul_apply, of_apply]
    push_cast at h'
    rw [h', Matrix.one_apply]
    simp [Fin.ext_iff]
  · intro i j
    have h := inv (RA g i) (RE g j)
    have e1 : RA g⁻¹ (RA g i) = i := by rw [map_inv]; exact (RA g).symm_apply_apply i
    have e2 : RE g⁻¹ (RE g j) = j := by rw [map_inv]; exact (RE g).symm_apply_apply j
    rw [e1, e2] at h
    simp only [of_apply, h]

theorem IsTable.trans {R : G →* Equiv.Perm (Fin 48)} {tx ty : ℕ} (h : IsTable R tx ty)
    (ps : List (List Bool)) (hp : ∀ j < 48, wt tx ty 0 (ps.getD j []) = j) (j : Fin 48) :
    ∃ g : G, R g 0 = j := by
  refine ⟨(IsospectralG3.wg 1 (ps.getD j []))⁻¹, Fin.ext ?_⟩
  rw [h.wg 1]
  simpa using hp j j.2

theorem trans_A (hA : IsTable RA tabAx tabAy) (j : Fin 48) : ∃ g : G, RA g 0 = j :=
  hA.trans pathsA (by decide +kernel) j
theorem trans_E (hE : IsTable RE tabEx tabEy) (j : Fin 48) : ∃ g : G, RE g 0 = j :=
  hE.trans pathsE (by decide +kernel) j

/-- The stabilizer of a sheet. -/
def stab {Q : Type*} [Group Q] {n : ℕ} (ρ : Q →* Equiv.Perm (Fin n)) (i : Fin n) : Subgroup Q where
  carrier := {q | ρ q i = i}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, ha]

theorem mem_stab {Q : Type*} [Group Q] {n : ℕ} {ρ : Q →* Equiv.Perm (Fin n)} {i : Fin n} {q : Q} :
    q ∈ stab ρ i ↔ ρ q i = i := Iff.rfl

section Coset

variable {Q : Type*} [Group Q] {n : ℕ} (ρ : Q →* Equiv.Perm (Fin n)) (i : Fin n)

/-- Cosets of the stabilizer give sheets. -/
def cosetMap : Q ⧸ stab ρ i → Fin n := Quotient.lift (fun a => ρ a i) (by
    intro a b hab
    have : ρ (a⁻¹ * b) i = i := QuotientGroup.leftRel_apply.1 hab
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at this
    exact this.symm)

theorem cosetMap_bijective (ht : ∀ j, ∃ q, ρ q i = j) : Function.Bijective (cosetMap ρ i) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b fun a b h => ?_
    refine Quotient.sound (QuotientGroup.leftRel_apply.2 ?_)
    change ρ (a⁻¹ * b) i = i
    have h : ρ a i = ρ b i := h
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← h]; exact (ρ a).symm_apply_apply i
  · intro j
    obtain ⟨a, ha⟩ := ht j
    exact ⟨Quotient.mk _ a, ha⟩

theorem index_stab (ht : ∀ j, ∃ q, ρ q i = j) : (stab ρ i).index = n := by
  rw [Subgroup.index, Nat.card_congr (Equiv.ofBijective _ (cosetMap_bijective ρ i ht))]; simp

/-- Points fixed on the coset space are fixed sheets. -/
theorem card_fixedBy (ht : ∀ j, ∃ q, ρ q i = j) (q : Q) :
    Nat.card (MulAction.fixedBy (Q ⧸ stab ρ i) q) =
      (Finset.univ.filter fun j => ρ q j = j).card := by
  have hf := cosetMap_bijective ρ i ht
  have hq : ∀ a, cosetMap ρ i (q • a) = ρ q (cosetMap ρ i a) := by
    intro a
    refine Quotient.inductionOn a fun a => ?_
    change ρ (q * a) i = ρ q (ρ a i)
    rw [map_mul]; rfl
  have e : MulAction.fixedBy (Q ⧸ stab ρ i) q ≃ {j // ρ q j = j} :=
    (Equiv.ofBijective _ hf).subtypeEquiv fun a => by
      rw [Equiv.ofBijective_apply, ← hq, hf.1.eq_iff]; rfl
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Coset

/-- Transitive actions in which every element fixes equally many points have almost conjugate
stabilizers. -/
theorem almostConjugate_stab {Q : Type*} [Group Q] [Finite Q] {n : ℕ}
    (ρ ρ' : Q →* Equiv.Perm (Fin n)) (i j : Fin n) (h : ∀ j, ∃ q, ρ q i = j)
    (h' : ∀ i, ∃ q, ρ' q j = i)
    (hc : ∀ q, (Finset.univ.filter fun k => ρ q k = k).card =
      (Finset.univ.filter fun k => ρ' q k = k).card) :
    (stab ρ i).AlmostConjugate (stab ρ' j) := by
  rw [Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq]
  intro q
  rw [card_fixedBy ρ i h, card_fixedBy ρ' j h', hc]

end IsospectralG3
