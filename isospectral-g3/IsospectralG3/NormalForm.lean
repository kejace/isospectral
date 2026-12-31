module

public import IsospectralG3.Arith

/-!
# Normal form of a generating pair

Two matrices of determinant one with traces `0` and `√2` whose product has trace `-√3` are
simultaneously conjugate, in `GL(2, ℝ)`, to `x` and `y`.
-/

@[expose] public section

namespace IsospectralG3

open IsospectralCore

open Matrix

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

theorem normal_form (X Y : M₂) (hX : X.det = 1) (hY : Y.det = 1) (tX : X.trace = 0)
    (tY : Y.trace = √2) (tXY : (X * Y).trace = -√3) :
    ∃ k : M₂, k.det ≠ 0 ∧ X * k = k * mx ∧ Y * k = k * my := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, X = !![a, b; c, d] := ⟨_, _, _, _, eta_fin_two X⟩
  obtain ⟨p, q, r, s, rfl⟩ : ∃ a b c d, Y = !![a, b; c, d] := ⟨_, _, _, _, eta_fin_two Y⟩
  simp only [det_fin_two_of] at hX hY
  simp only [trace_fin_two_of] at tX tY
  have tXY : a * p + b * r + (c * q + d * s) = -√3 := by
    simpa [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using tXY
  obtain rfl : d = -a := by linarith
  obtain rfl : s = √2 - p := by linarith
  have CH : a * a + b * c = -1 := by linarith
  have E11 : (a * p + b * r) + (p * a + q * c) = √2 * a - √3 := by linarith
  have E12 : (a * q + b * (√2 - p)) + (p * b + q * -a) = √2 * b := by ring
  have E21 : (c * p + -a * r) + (r * a + (√2 - p) * c) = √2 * c := by ring
  have E22 : (c * q + -a * (√2 - p)) + (r * b + (√2 - p) * -a) = √2 * -a - √3 := by linarith
  let W : M₂ := !![p - √2/2 + (1 - √3)/2 * a, q + (1 - √3)/2 * b;
    r + (1 - √3)/2 * c, √2 - p - √2/2 + (1 - √3)/2 * -a]
  have hW : W.det = 0 := by
    simp only [W, det_fin_two_of]
    linear_combination hY - (1 - √3)/2 * tXY + ((1 - √3)/2)^2 * hX - h2/4 - h3/4
  obtain ⟨e, he, hWe⟩ := exists_mulVec_eq_zero_iff.2 hW
  have w1 : (p - √2/2 + (1 - √3)/2 * a) * e 0 + (q + (1 - √3)/2 * b) * e 1 = 0 := by
    have := congrFun hWe 0
    simpa [W, mulVec, dotProduct, Fin.sum_univ_two] using this
  have w2 : (r + (1 - √3)/2 * c) * e 0 + (√2 - p - √2/2 + (1 - √3)/2 * -a) * e 1 = 0 := by
    have := congrFun hWe 1
    simpa [W, mulVec, dotProduct, Fin.sum_univ_two] using this
  have hne : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact he (by ext i; fin_cases i <;> simp [h.1, h.2])
  generalize e 0 = u at *
  generalize e 1 = v at *
  refine ⟨!![u, -(a * u + b * v); v, -(c * u + -a * v)], ?_, ?_, ?_⟩
  · rw [det_fin_two_of]
    intro h
    have h' : (c * u - a * v) ^ 2 + v ^ 2 = 0 := by
      linear_combination -c * h + v ^ 2 * CH
    have hv : v = 0 := by nlinarith [sq_nonneg (c * u - a * v), sq_nonneg v]
    have hcu : c * u = 0 := by
      subst hv; nlinarith [sq_nonneg (c * u)]
    rcases mul_eq_zero.1 hcu with hc | hu
    · subst hc; nlinarith [mul_self_nonneg a]
    · rcases hne with h | h <;> contradiction
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mx, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -u * CH
    · linear_combination -v * CH
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [my, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination w1
    · linear_combination a * w1 + b * w2 - u * E11 - v * E12 - (1 - √3)/2 * u * CH
    · linear_combination w2
    · linear_combination c * w1 - a * w2 - u * E21 - v * E22 - (1 - √3)/2 * v * CH

end IsospectralG3
