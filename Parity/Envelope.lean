module

public import TSP.Weighted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

/-! Homogeneous evaluation and the coefficient tests for the real interval. -/
namespace TSP.Mix
open Hom Block

def value (u v : ℝ) : Poly → ℝ
  | [] => 0
  | a :: t => a * u ^ t.length + v * value u v t

def ratio (h : ℕ) (r : Row) (u v : ℝ) :=
  value u v (top h r) / value u v (base h r)

def point (r : Row) (u v : ℝ) := (r.lo*u + r.hi*v) / (r.den*u + r.den*v)

def Contracts (r : Row) (u v : ℝ) : Prop :=
  0 < value u v (base 4 r) ∧ 0 < value u v (base 6 r) ∧
    ratio 4 r u v ^ 499 * ratio 6 r u v ^ 141 ≤ 1 - point r u v ^ 2 / 100000

section
variable {u v : ℝ}

theorem value_nn (hu : 0 ≤ u) (hv : 0 ≤ v) (p : Poly) : 0 ≤ value u v p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => rw [value]; positivity

theorem value_lt (hu : 0 ≤ u) (hv : 0 < v) (p q : Poly) (h : below p q) :
    value u v p < value u v q := by
  induction p generalizing q with
  | nil => simp [below] at h
  | cons a p ih =>
    cases q with
    | nil => simp [below] at h
    | cons b q =>
      have step (hab : a ≤ b) (ht : below p q) :
          value u v (a :: p) < value u v (b :: q) := by
        rw [value, value, (strict 0 1 (by decide) p q ht).1]
        exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hab)
          (by positivity)) (mul_lt_mul_of_pos_left (ih q ht) hv)
      cases p <;> cases q <;> simp only [below, Bool.and_eq_true, decide_eq_true_eq] at h
      · simpa [value] using h
      · cases h.2
      · cases h.2
      · exact step h.1 h.2

variable (u v : ℝ)

theorem value_plus (p q : Poly) (h : p.length = q.length) :
    value u v (plus p q) = value u v p + value u v q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [value, plus]
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [plus, value, len_plus p q h, ih q h, value, value, h, Nat.cast_add]
      ring

theorem value_scale (a : ℕ) (p : Poly) :
    value u v (scale a p) = a * value u v p := by
  induction p with
  | nil => simp [scale, value]
  | cons b p ih =>
    rw [scale, value, len_scale, ih, value, Nat.cast_mul]
    ring

theorem value_pad (p : Poly) (n : ℕ) :
    value u v (p ++ List.replicate n 0) = value u v p * u^n := by
  induction p with
  | nil =>
    simp only [List.nil_append, value, zero_mul]
    induction n <;> simp [List.replicate_succ, value, *]
  | cons a p ih =>
    rw [List.cons_append, value, List.length_append, List.length_replicate, pow_add, ih, value]
    ring

theorem value_line (a b : ℕ) (p : Poly) :
    value u v (line a b p) = (a*u+b*v) * value u v p := by
  have pad : value u v (p ++ [0]) = value u v p * u := by simpa using value_pad u v p 1
  rw [line, value_plus _ _ _ _ (by simp), value_scale, pad, value, value_scale]
  push_cast
  ring

theorem value_mul (p q : Poly) :
    value u v (mul p q) = value u v p * value u v q := by
  cases q with
  | nil => simp [mul, value]
  | cons b q =>
    change value u v (times b q p) = _
    induction p with
    | nil => simpa [times, value] using value_pad u v [] q.length
    | cons a p ih =>
      rw [times, value_plus _ _ _ _ (by simp only [len_scale, List.length_append,
        List.length_cons, List.length_replicate, len_times]; omega), value_scale, value_pad,
        show value u v (0 :: times b q p) = (0 : ℕ) * u ^ (times b q p).length + v * value u v (times b q p) from rfl, ih,
        show value u v (a :: p) = a * u ^ p.length + v * value u v p from rfl]
      push_cast
      ring
end

/-- On the lower intervals, compare after multiplying through by the squared denominator. -/
def lowTest (h : ℕ) (r : Row) :=
  let squareLine a b p := line a b (line a b p)
  let bound := fun p => scale 5 (squareLine r.den r.den p)
  let p := bound (top h r)
  let q := squareLine r.lo r.hi (base h r)
  (p.length == q.length) && below (plus p q) (bound (base h r))

def highTest (r : Row) :=
  let f := mul (top 4 r) (base 6 r)
  let g := mul (top 6 r) (base 4 r)
  let w := mul (base 4 r) (base 6 r)
  (f.length == g.length) &&
    below (scale 100000 (plus (scale (499*83204) f) (scale (141*105333) g)))
      (scale (640*105333*83204) w)

end TSP.Mix
