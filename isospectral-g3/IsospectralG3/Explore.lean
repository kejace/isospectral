module

public import IsospectralG3.Arith

/-!
# The kernel-checked search

`node` walks the tree of group elements with bounded norm, carrying the images of all sheets of a
finite cover, and checks that short elements have no fixed sheet. The `force` functions only
evaluate their arguments, which keeps kernel terms small.
-/

@[expose] public section

namespace IsospectralG3

open IsospectralCore

/-- Evaluate a natural number, then continue. -/
def forceN (n : ℕ) (k : ℕ → Bool) : Bool :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

/-- Evaluate an integer, then continue. -/
def forceI (a : ℤ) (k : ℤ → Bool) : Bool :=
  match a with
  | .ofNat n => forceN n fun n => k (.ofNat n)
  | .negSucc n => forceN n fun n => k (.negSucc n)

/-- Evaluate a point, then continue. -/
def forceS (t : St) (k : St → Bool) : Bool :=
  match t with
  | ⟨m, p, q, r, s⟩ =>
    forceI p fun p => forceI q fun q => forceI r fun r => forceI s fun s => k ⟨m, p, q, r, s⟩

theorem forceN_eq (n k) : forceN n k = k n := by cases n <;> rfl
theorem forceI_eq (a k) : forceI a k = k a := by cases a <;> simp [forceI, forceN_eq]
theorem forceS_eq (t k) : forceS t k = k t := by cases t; simp [forceS, forceI_eq]

/-- Entry `i` of a table packed with one byte per entry. -/
def look (T i : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul 8 i)) 256

/-- Apply a table to all entries, evaluating each, then continue. -/
def mapL (T : ℕ) : List ℕ → (List ℕ → Bool) → Bool
  | [], k => k []
  | a :: l, k => forceN (look T a) fun a => mapL T l fun l => k (a :: l)

theorem mapL_eq (T l k) : mapL T l k = k (l.map (look T)) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp [mapL, forceN_eq, ih]

/-- No entry of the list equals its position (counted from `j`). -/
def nofix : ℕ → List ℕ → Bool
  | _, [] => true
  | j, a :: l => !(Nat.beq a j) && nofix (j + 1) l

/-- The check at one group element: it is `± 1`, or long, or fixes no sheet. -/
def chk (thr : ℤ) (t : St) (L : List ℕ) : Bool :=
  t.isOne || decide (thr ≤ t.tr2) || nofix 0 L

/-- Is the neighbour `c` of a point of norm `n` to be visited from there? It must be longer, not too
long, and have no neighbour shorter than `n`; this avoids most repeated visits. -/
def adm (B n : ℤ) (c : St) : Bool :=
  decide (n < c.nm) && decide (c.nm ≤ B) && decide (n ≤ c.mulY.nm) &&
  decide (n ≤ c.mulY.mulY.mulY.nm) && decide (n ≤ c.mulX.mulY.nm) &&
  decide (n ≤ c.mulX.mulY.mulY.mulY.nm)

/-- The search: `tx, ty, tz` are the tables of `x, y, y³`; `B` bounds twice the norm. -/
def node (tx ty tz : ℕ) (thr B : ℤ) : ℕ → St → List ℕ → Bool
  | 0, _, _ => false
  | f + 1, t, L =>
    forceS t.mulX fun u => mapL tx L fun K => forceI t.nm fun n =>
    chk thr t L && chk thr u K &&
    (forceS t.mulY fun c =>
      !adm B n c ||
        mapL ty L fun M => node tx ty tz thr B f c M) &&
    (forceS t.mulY.mulY.mulY fun c =>
      !adm B n c ||
        mapL tz L fun M => node tx ty tz thr B f c M) &&
    (forceS u.mulY fun c =>
      !adm B n c ||
        mapL ty K fun M => node tx ty tz thr B f c M) &&
    (forceS u.mulY.mulY.mulY fun c =>
      !adm B n c ||
        mapL tz K fun M => node tx ty tz thr B f c M)

/-- The identity matrix. -/
def one : St := ⟨.g1, 2, 0, 0, 0⟩

theorem node_succ {tx ty tz : ℕ} {thr B : ℤ} {f : ℕ} {t : St} {L : List ℕ}
    (h : node tx ty tz thr B f t L = true) : ∃ f',
    chk thr t L = true ∧ chk thr t.mulX (L.map (look tx)) = true ∧
    (adm B t.nm t.mulY = true →
      node tx ty tz thr B f' t.mulY (L.map (look ty)) = true) ∧
    (adm B t.nm t.mulY.mulY.mulY = true →
      node tx ty tz thr B f' t.mulY.mulY.mulY (L.map (look tz)) = true) ∧
    (adm B t.nm t.mulX.mulY = true →
      node tx ty tz thr B f' t.mulX.mulY ((L.map (look tx)).map (look ty)) = true) ∧
    (adm B t.nm t.mulX.mulY.mulY.mulY = true →
      node tx ty tz thr B f' t.mulX.mulY.mulY.mulY ((L.map (look tx)).map (look tz)) = true) := by
  cases f with
  | zero => simp [node] at h
  | succ f =>
    refine ⟨f, ?_⟩
    simp only [node, forceS_eq, mapL_eq, forceI_eq, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨h1, h2, fun a => h3.resolve_left (by simp [a]), fun a => h4.resolve_left (by simp [a]),
      fun a => h5.resolve_left (by simp [a]), fun a => h6.resolve_left (by simp [a])⟩

end IsospectralG3
