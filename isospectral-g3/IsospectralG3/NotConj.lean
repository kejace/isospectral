module

public import IsospectralG3.Short
public import IsospectralG3.Search
public import IsospectralG3.SearchD

/-!
# The two groups are not conjugate

`Γ₁` and `Γ₂` are the stabilizers of a sheet in the two actions of degree 48. No element of
`GL(2, ℝ)` conjugates `Γ₂` into `Γ₁`: the first cover has a double cover without short elements,
while `Γ₂` contains `u, v, u v` with squared traces `12, 12, 64`, and one of the three must lift.
-/

@[expose] public section

namespace IsospectralG3

open IsospectralCore

open Matrix

/-- The permutation representation `R` is given by the tables `tx, ty` (right action). -/
structure IsTable {n : ℕ} (R : G →* Equiv.Perm (Fin n)) (tx ty : ℕ) : Prop where
  x : ∀ i, (R gx⁻¹ i).val = look tx i.val
  y : ∀ i, (R gy⁻¹ i).val = look ty i.val

/-- Follow a word (`false = x`, `true = y`) in the group. -/
noncomputable def wg (g : G) (w : List Bool) : G := w.foldl (fun g b => g * bif b then gy else gx) g
/-- Follow a word in integral coordinates. -/
def ws (t : St) (w : List Bool) : St := w.foldl (fun t b => bif b then t.mulY else t.mulX) t
/-- Follow a word on the sheets. -/
def wt (tx ty i : ℕ) (w : List Bool) : ℕ := w.foldl (fun i b => look (bif b then ty else tx) i) i

theorem rep_wg {g t} (h : Rep g t) (w : List Bool) : Rep (wg g w) (ws t w) := by
  induction w generalizing g t with
  | nil => exact h
  | cons b w ih => cases b; exacts [ih h.x, ih h.y]

theorem IsTable.wg {n : ℕ} {R : G →* Equiv.Perm (Fin n)} {tx ty : ℕ} (h : IsTable R tx ty)
    (g : G) (w : List Bool) (i : Fin n) :
    (R (wg g w)⁻¹ i).val = wt tx ty (R g⁻¹ i).val w := by
  induction w generalizing g with
  | nil => rfl
  | cons b w ih =>
    have := ih (g * bif b then gy else gx)
    refine this.trans ?_
    rw [_root_.mul_inv_rev, map_mul, Equiv.Perm.mul_apply]
    cases b
    · simp only [Bool.cond_false, h.x]; rfl
    · simp only [Bool.cond_true, h.y]; rfl

/-- The word `u`. -/
def wu : List Bool :=
  [false, true, false, true, true, true, false, true, false, true, true, false]
/-- The word `v`. -/
def wv : List Bool := [false, true, true, true, false, true, false, true, true, true]

theorem tr_u : (mat (wg 1 wu)).trace ^ 2 = 12 := by
  rw [(rep_wg rep_one wu).tr, show (ws one wu).tr2 = 12 by decide +kernel]; norm_num
theorem tr_v : (mat (wg 1 wv)).trace ^ 2 = 12 := by
  rw [(rep_wg rep_one wv).tr, show (ws one wv).tr2 = 12 by decide +kernel]; norm_num
theorem wg_mul (g h : G) (w : List Bool) : g * wg h w = wg (g * h) w := by
  induction w generalizing h with
  | nil => rfl
  | cons b w ih => exact (ih _).trans (by rw [← mul_assoc]; rfl)
theorem tr_uv : (mat (wg 1 wu * wg 1 wv)).trace ^ 2 = 64 := by
  rw [wg_mul, mul_one, (rep_wg (rep_wg rep_one wu) wv).tr,
    show (ws (ws one wu) wv).tr2 = 64 by decide +kernel]; norm_num

variable {RA : G →* Equiv.Perm (Fin 48)} {RD : G →* Equiv.Perm (Fin 96)}
  {RE : G →* Equiv.Perm (Fin 48)}

/-- Elements of the double cover are long. -/
theorem long_D (hD : IsTable RD tabDx tabDy) (g : G) : Good RD 100 g :=
  short RD 100 tabDx tabDy tabDz 1568 60 searchD hD.x hD.y (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) g

/-- The first cover is torsion-free. -/
theorem free_A (hA : IsTable RA tabAx tabAy) (g : G) : Good RA 5 g :=
  short RA 5 tabAx tabAy tabAz 48 40 searchA hA.x hA.y (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) g

/-- The second cover is torsion-free. -/
theorem free_E (hE : IsTable RE tabEx tabEy) (g : G) : Good RE 5 g :=
  short RE 5 tabEx tabEy tabEz 48 40 searchE hE.x hE.y (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) g

theorem proj (hA : IsTable RA tabAx tabAy) (hD : IsTable RD tabDx tabDy) (g : G) :
    ∀ (i : Fin 96) (j : Fin 48), i.val % 48 = j.val → (RD g⁻¹ i).val % 48 = (RA g⁻¹ j).val := by
  have tx : ∀ i < 96, look tabDx i % 48 = look tabAx (i % 48) := by decide +kernel
  have ty : ∀ i < 96, look tabDy i % 48 = look tabAy (i % 48) := by decide +kernel
  refine G_induction (P := fun g => ∀ (i : Fin 96) (j : Fin 48), i.val % 48 = j.val →
    (RD g⁻¹ i).val % 48 = (RA g⁻¹ j).val) ?_ ?_ ?_ g
  · intro i j h; simpa using h
  · intro g ih i j h
    rw [_root_.mul_inv_rev, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hD.x,
      hA.x, tx _ (Fin.is_lt _), ih i j h]
  · intro g ih i j h
    rw [_root_.mul_inv_rev, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hD.y,
      hA.y, ty _ (Fin.is_lt _), ih i j h]

theorem deck (hD : IsTable RD tabDx tabDy) (g : G) :
    ∀ i j : Fin 96, j.val = (i.val + 48) % 96 → (RD g⁻¹ j).val = ((RD g⁻¹ i).val + 48) % 96 := by
  have tx : ∀ i < 96, look tabDx ((i + 48) % 96) = (look tabDx i + 48) % 96 := by decide +kernel
  have ty : ∀ i < 96, look tabDy ((i + 48) % 96) = (look tabDy i + 48) % 96 := by decide +kernel
  refine G_induction (P := fun g => ∀ i j : Fin 96, j.val = (i.val + 48) % 96 →
    (RD g⁻¹ j).val = ((RD g⁻¹ i).val + 48) % 96) ?_ ?_ ?_ g
  · intro i j h; simpa using h
  · intro g ih i j h
    rw [_root_.mul_inv_rev, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hD.x, hD.x,
      ih i j h, tx _ (Fin.is_lt _)]
  · intro g ih i j h
    rw [_root_.mul_inv_rev, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hD.y, hD.y,
      ih i j h, ty _ (Fin.is_lt _)]

/-- An element of squared trace `t`, `4 < t < 100`, fixes no sheet of the double cover. -/
theorem moves (hD : IsTable RD tabDx tabDy) (g : G) (t : ℝ) (h : (mat g).trace ^ 2 = t)
    (h1 : 4 < t) (h2 : t < 100) (i : Fin 96) : RD g⁻¹ i ≠ i := by
  rcases long_D hD g with rfl | rfl | h' | h'
  · norm_num [trace_one] at h; linarith
  · rw [gx_sq_mat] at h; norm_num [trace_one] at h; linarith
  · rw [h] at h'; norm_num at h'; linarith
  · intro e
    apply h' i
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq] at e
    exact e.symm

/-- Among `a, b, a b` in the first group, not all three have squared trace in `(4, 100)`. -/
theorem no_triple (hA : IsTable RA tabAx tabAy) (hD : IsTable RD tabDx tabDy) (j : Fin 48)
    (a b : G) (ha : RA a j = j) (hb : RA b j = j)
    (t1 t2 t3 : ℝ) (h1 : (mat a).trace ^ 2 = t1) (h2 : (mat b).trace ^ 2 = t2)
    (h3 : (mat (a * b)).trace ^ 2 = t3) (b1 : 4 < t1 ∧ t1 < 100) (b2 : 4 < t2 ∧ t2 < 100)
    (b3 : 4 < t3 ∧ t3 < 100) : False := by
  have ha' : RA a⁻¹ j = j := by rw [map_inv, Equiv.Perm.inv_eq_iff_eq, ha]
  have hb' : RA b⁻¹ j = j := by rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hb]
  let i : Fin 96 := ⟨j.val, by omega⟩
  have hi : i.val % 48 = j.val := Nat.mod_eq_of_lt j.2
  have pa := proj hA hD a i j hi
  have pb := proj hA hD b i j hi
  rw [ha'] at pa; rw [hb'] at pb
  have ma := moves hD a t1 h1 b1.1 b1.2 i
  have mb := moves hD b t2 h2 b2.1 b2.2 i
  have mab := moves hD (a * b) t3 h3 b3.1 b3.2 i
  have la := (RD a⁻¹ i).2
  have lb := (RD b⁻¹ i).2
  have iv : i.val = j.val := rfl
  have ea : (RD a⁻¹ i).val = (i.val + 48) % 96 := by
    have : (RD a⁻¹ i).val ≠ i.val := fun h => ma (Fin.ext h)
    omega
  have eb : (RD b⁻¹ i).val = (i.val + 48) % 96 := by
    have : (RD b⁻¹ i).val ≠ i.val := fun h => mb (Fin.ext h)
    omega
  apply mab
  apply Fin.ext
  rw [_root_.mul_inv_rev, map_mul, Equiv.Perm.mul_apply, deck hD b i _ ea, eb]
  omega

/-- **The groups are not conjugate.** No `k ∈ GL(2, ℝ)` conjugates the stabilizer of sheet `22` of
the second cover into the stabilizer of a sheet of the first, even up to sign. -/
theorem not_conj (hA : IsTable RA tabAx tabAy) (hD : IsTable RD tabDx tabDy)
    (hE : IsTable RE tabEx tabEy) (j : Fin 48) (k k' : Matrix (Fin 2) (Fin 2) ℝ) (hk : k' * k = 1)
    (H : ∀ g : G, RE g 22 = 22 →
      ∃ h : G, RA h j = j ∧ (mat h = k * mat g * k' ∨ mat h = -(k * mat g * k'))) : False := by
  have fx : ∀ w, wt tabEx tabEy 22 w = 22 → RE (wg 1 w) 22 = 22 := by
    intro w hw
    have : RE (wg 1 w)⁻¹ 22 = 22 := by
      apply Fin.ext; rw [hE.wg 1 w 22]; simpa using hw
    rwa [map_inv, Equiv.Perm.inv_eq_iff_eq, eq_comm] at this
  have hu := fx wu (by decide +kernel)
  have hv := fx wv (by decide +kernel)
  obtain ⟨a, ha, ea⟩ := H _ hu
  obtain ⟨b, hb, eb⟩ := H _ hv
  have tc : ∀ m : Matrix (Fin 2) (Fin 2) ℝ, (k * m * k').trace = m.trace := fun m => by
    rw [trace_mul_comm, ← mul_assoc, hk, one_mul]
  have mm : k * mat (wg 1 wu) * k' * (k * mat (wg 1 wv) * k') =
      k * mat (wg 1 wu * wg 1 wv) * k' := by
    rw [mat_mul]
    calc _ = k * mat (wg 1 wu) * (k' * k) * mat (wg 1 wv) * k' := by simp only [mul_assoc]
      _ = _ := by rw [hk, mul_one]; simp only [mul_assoc]
  refine no_triple hA hD j a b ha hb 12 12 64 ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
  · rw [← tr_u]; rcases ea with e | e <;> rw [e] <;> simp [tc]
  · rw [← tr_v]; rcases eb with e | e <;> rw [e] <;> simp [tc]
  · rw [← tr_uv, mat_mul]
    rcases ea with e | e <;> rcases eb with e' | e' <;> rw [e, e'] <;>
      simp only [neg_mul, mul_neg, neg_neg, trace_neg, neg_sq, mm, tc]

end IsospectralG3
