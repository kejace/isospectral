module

public import IsospectralG3.Cover

/-!
# Short elements have no fixed sheets

`short`: if the search succeeds up to a bound determined by the threshold, no element of `G` other
than `± 1` with squared trace below the threshold fixes a sheet.
-/

@[expose] public section

namespace IsospectralG3

open IsospectralCore

open Matrix

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

theorem finite_nm (C : ℤ) : {t : St | t.nm ≤ C}.Finite := by
  let I := Set.Icc (-C) C
  have hI : I.Finite := Set.finite_Icc _ _
  let f : Gr × ℤ × ℤ × ℤ × ℤ → St := fun v => ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2⟩
  have hG : (Set.univ : Set Gr).Finite :=
    Set.Finite.ofFinset {.g1, .g2, .g3, .g6} (by intro x; cases x <;> simp)
  refine ((hG.prod (hI.prod (hI.prod (hI.prod hI)))).image f).subset ?_
  rintro ⟨m, p, q, r, s⟩ h
  refine ⟨(m, p, q, r, s), ?_, rfl⟩
  have key (a : ℤ) : a ≤ a * a ∧ -a ≤ a * a := by
    constructor <;> rcases le_or_gt a 0 with h | h <;> nlinarith [mul_self_nonneg a]
  have := key p; have := key q; have := key r; have := key s
  have := mul_self_nonneg p; have := mul_self_nonneg q
  have := mul_self_nonneg r; have := mul_self_nonneg s
  simp only [Set.mem_ofPred_eq] at h
  simp only [Set.mem_prod, Set.mem_univ, true_and, I, Set.mem_Icc]
  cases m <;> simp only [St.nm] at h <;> omega

theorem finite_ball (C : ℝ) : {g : G | nsq (mat g) ≤ C}.Finite := by
  choose f hf using exists_rep
  refine Set.Finite.of_finite_image (f := f) ((finite_nm ⌊2 * C⌋).subset ?_) ?_
  · rintro _ ⟨g, hg, rfl⟩
    have := (hf g).nsq
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [Int.le_floor]; linarith
  · intro a _ b _ e
    exact mat_inj (by rw [← (hf a).1, ← (hf b).1, e])

theorem exists_nearest (k : M₂) (hk : k.det = 1) :
    ∃ h : G, ∀ h' : G, nsq (k.adjugate * mat h) ≤ nsq (k.adjugate * mat h') := by
  let C := nsq (k.adjugate * mat 1)
  have hfin : {h : G | nsq (k.adjugate * mat h) ≤ C}.Finite := by
    refine (finite_ball (nsq k * C)).subset fun h hh => ?_
    simp only [Set.mem_ofPred_eq] at hh ⊢
    have e : mat h = k * (k.adjugate * mat h) := by
      rw [← mul_assoc, mul_adjugate, hk, one_smul, one_mul]
    rw [e]
    exact (nsq_mul_le _ _).trans (mul_le_mul_of_nonneg_left hh (nsq_nonneg k))
  obtain ⟨h, hh, hm⟩ := Set.exists_min_image _ (fun h : G => nsq (k.adjugate * mat h)) hfin
    ⟨1, le_refl C⟩
  refine ⟨h, fun h' => ?_⟩
  by_cases hc : nsq (k.adjugate * mat h') ≤ C
  · exact hm h' hc
  · exact le_trans hh (not_le.1 hc).le

variable {n : ℕ} (R : G →* Equiv.Perm (Fin n)) (thr : ℤ)

theorem Good.pm (hxx : R (gx * gx) = 1) {g c : G} (h : Good R thr c) (e : PM g c) :
    Good R thr g := by
  rcases e with rfl | rfl
  · exact h
  rcases h with rfl | rfl | h | h
  · exact .inr (.inl (one_mul _))
  · exact .inl gx_pow4
  · refine .inr (.inr (.inl ?_))
    rw [mat_mul, gx_sq_mat]; simpa using h
  · refine .inr (.inr (.inr ?_))
    rw [map_mul, hxx, mul_one]; exact h

theorem Good.of_conj {g : G} (h : G) (H : Good R thr (h⁻¹ * g * h)) : Good R thr g := by
  have e : g = h * (h⁻¹ * g * h) * h⁻¹ := by group
  rcases H with H | H | H | H
  · left; rw [e, H]; group
  · right; left; rw [e, H, ← central]; group
  · refine .inr (.inr (.inl ?_))
    have : (mat g).trace = (mat (h⁻¹ * g * h)).trace := by
      rw [mat_mul, trace_mul_comm, ← mat_mul]; congr 2; group
    rwa [this]
  · refine .inr (.inr (.inr fun i hi => H (R h⁻¹ i) ?_))
    simp [hi]

/-- **Short elements fix no sheet.** -/
theorem short (tx ty tz : ℕ) (B : ℤ) (f : ℕ)
    (hn : node tx ty tz thr B f one (List.range n) = true)
    (hx : ∀ i, (R gx⁻¹ i).val = look tx i.val) (hy : ∀ i, (R gy⁻¹ i).val = look ty i.val)
    (hz : ∀ i < n, look ty (look ty (look ty i)) = look tz i)
    (hxx : ∀ i < n, look tx (look tx i) = i)
    (h4 : 4 ≤ thr) (hB : 16 * (thr - 2) ≤ B) (g : G) : Good R thr g := by
  have hR : R (gx * gx) = 1 := by
    rw [← _root_.inv_inj, ← map_inv, inv_one]
    ext i
    rw [_root_.mul_inv_rev, map_mul, Equiv.Perm.mul_apply, hx, hx, hxx _ i.2]; rfl
  by_cases ht : (thr : ℝ) ≤ (mat g).trace ^ 2
  · exact .inr (.inr (.inl ht))
  obtain ⟨t, hrep⟩ := exists_rep g
  have ht' : (mat g).trace ^ 2 ≤ thr - 1 := by
    rw [hrep.tr] at ht ⊢
    have : t.tr2 < thr := by exact_mod_cast not_le.1 ht
    have : t.tr2 ≤ thr - 1 := by omega
    exact_mod_cast this
  have h4' : (4 : ℝ) ≤ thr := by exact_mod_cast h4
  obtain ⟨k, hk, hN⟩ := balance (mat g) (det_mat g)
  have hN' : nsq (k.adjugate * mat g * k) ≤ thr - 2 := by rcases hN with h | h <;> linarith
  obtain ⟨h, hh⟩ := exists_nearest k hk
  have hr : nsq (k.adjugate * mat h) ^ 2 ≤ 8 := by
    refine descent _ (by rw [det_mul, det_adjugate, hk, det_mat]; simp) ?_ ?_ ?_ ?_
    · simpa only [mat_mul, mat_gx, mat_gy, mul_assoc] using hh (h * gy)
    · simpa only [mat_mul, mat_gx, mat_gy, mul_assoc] using hh (h * (gy * gy * gy))
    · simpa only [mat_mul, mat_gx, mat_gy, mul_assoc] using hh (h * gx * gy)
    · simpa only [mat_mul, mat_gx, mat_gy, mul_assoc] using hh (h * gx * (gy * gy * gy))
  apply Good.of_conj R thr h
  set r := k.adjugate * mat h with hrdef
  have e : mat (h⁻¹ * g * h) = r.adjugate * (k.adjugate * mat g * k) * r := by
    have hk' : k * k.adjugate = 1 := by rw [mul_adjugate, hk, one_smul]
    have hk'' : r.adjugate * k.adjugate = (mat h).adjugate := by
      rw [← adjugate_mul_distrib, hrdef, ← mul_assoc, hk', one_mul]
    calc mat (h⁻¹ * g * h) = (mat h).adjugate * mat g * mat h := by
          rw [mat_mul, mat_mul, mat_inv]
      _ = (r.adjugate * k.adjugate) * mat g * ((k * k.adjugate) * mat h) := by
          rw [hk'', hk', one_mul]
      _ = _ := by rw [hrdef]; simp only [mul_assoc]
  have hb : nsq (mat (h⁻¹ * g * h)) ≤ 8 * (thr - 2) := by
    rw [e]
    calc _ ≤ nsq r.adjugate * nsq (k.adjugate * mat g * k) * nsq r :=
          (nsq_mul_le _ _).trans (mul_le_mul_of_nonneg_right (nsq_mul_le _ _) (nsq_nonneg _))
      _ = nsq r ^ 2 * nsq (k.adjugate * mat g * k) := by rw [nsq_adjugate]; ring
      _ ≤ 8 * (thr - 2) := mul_le_mul hr hN' (nsq_nonneg _) (by norm_num)
  have h1 : Seen R tx ty tz thr B 1 := by
    refine ⟨f, one, rep_one, ?_⟩
    have : images R 1 = List.range n := by
      simp only [images, inv_one, map_one, Equiv.Perm.coe_one, id]
      exact List.ext_getElem (by simp) (by simp)
    rw [this]; exact hn
  obtain ⟨c, hc, hgc⟩ := coverage R tx ty tz thr B hx hy hz h1 (h⁻¹ * g * h) (by
    have : (16 * ((thr:ℝ) - 2)) ≤ B := by exact_mod_cast hB
    linarith)
  obtain ⟨g1, g2, -⟩ := hc.step R tx ty tz thr B hx hy hz
  rcases hgc with e | e
  · exact g1.pm R thr hR e
  · exact g2.pm R thr hR e

end IsospectralG3
