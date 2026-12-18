module

public import Std

@[expose] public section

/-!
An exact interval certificate. The list [a₀, …, aₙ] denotes
  a₀ Xⁿ + a₁ Xⁿ⁻¹ Y + ... + aₙ Yⁿ.
The two arguments are the denominator and numerator of a rational.
No subtraction, floating-point operations or casts to real numbers enter
the certificate. Leading or trailing zero coefficients matter.
-/
namespace TSP.Hom

abbrev Poly := List Nat

def ev (x y : Nat) : Poly → Nat
  | [] => 0
  | a :: t => a * x ^ t.length + y * ev x y t

theorem ev_cons (x y a : Nat) (t : Poly) : ev x y (a :: t) = a * x ^ t.length + y * ev x y t := rfl

def plus : Poly → Poly → Poly
  | a :: p, b :: q => (a+b) :: plus p q
  | _, _ => []

def scale (a : Nat) : Poly → Poly
  | [] => []
  | b :: t => (a*b) :: scale a t

@[simp] theorem len_scale (a : Nat) (p : Poly) : (scale a p).length = p.length := by
  induction p <;> simp [scale, *]

theorem len_plus (p q : Poly) (h : p.length = q.length) :
    (plus p q).length = p.length := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [plus, ih q h]

theorem ev_plus (x y : Nat) (p q : Poly) (h : p.length = q.length) :
    ev x y (plus p q) = ev x y p + ev x y q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [ev, plus]
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [plus, ev, len_plus p q h, ih q h, ev, ev, h, Nat.add_mul, Nat.mul_add]
      ac_rfl

theorem ev_scale (x y a : Nat) (p : Poly) :
    ev x y (scale a p) = a * ev x y p := by
  induction p with
  | nil => simp [scale, ev]
  | cons b p ih =>
    rw [scale, ev, len_scale, ih, ev, Nat.mul_add]
    ac_rfl

theorem ev_pad (x y : Nat) (p : Poly) (n : Nat) :
    ev x y (p ++ List.replicate n 0) = ev x y p * x^n := by
  induction p with
  | nil =>
    simp only [List.nil_append, ev, Nat.zero_mul]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ev, ih]
  | cons a p ih =>
    rw [List.cons_append, ev, List.length_append, List.length_replicate,
        Nat.pow_add, ih, ev, Nat.add_mul]
    ac_rfl

/-- Multiply by a X + b Y. -/
def line (a b : Nat) (p : Poly) : Poly :=
  plus (scale a (p ++ [0])) (0 :: scale b p)

@[simp] theorem len_line (a b : Nat) (p : Poly) :
    (line a b p).length = p.length + 1 := by
  unfold line
  rw [len_plus _ _ (by simp)]
  simp

theorem ev_line (x y a b : Nat) (p : Poly) :
    ev x y (line a b p) = (a*x+b*y) * ev x y p := by
  unfold line
  have pad : ev x y (p ++ [0]) = ev x y p * x := by
    simpa using ev_pad x y p 1
  rw [ev_plus _ _ _ _ (by simp), ev_scale, pad, ev, ev_scale, Nat.zero_mul,
      Nat.zero_add, Nat.add_mul]
  ac_rfl

def lp (a b : Nat) : Nat → Poly
  | 0 => [1]
  | n+1 => line a b (lp a b n)

@[simp] theorem len_lp (a b n : Nat) : (lp a b n).length = n+1 := by
  induction n <;> simp [lp, *]

theorem ev_lp (x y a b n : Nat) : ev x y (lp a b n) = (a*x+b*y)^n := by
  induction n with
  | zero => simp [lp, ev]
  | succ n ih => rw [lp, ev_line, ih, Nat.pow_succ, Nat.mul_comm]

/-- Substitution (X,Y) ↦ (c X + d Y, a X + b Y). -/
def change (c d a b : Nat) : Poly → Poly
  | [] => []
  | i :: t => plus (scale i (lp c d t.length)) (line a b (change c d a b t))

@[simp] theorem len_change (c d a b : Nat) (p : Poly) :
    (change c d a b p).length = p.length := by
  induction p with
  | nil => rfl
  | cons i t ih =>
    rw [change, len_plus _ _ (by simp [ih])]
    simp

theorem ev_change (x y c d a b : Nat) (p : Poly) :
    ev x y (change c d a b p) = ev (c*x+d*y) (a*x+b*y) p := by
  induction p with
  | nil => rfl
  | cons i t ih =>
    rw [change, ev_plus _ _ _ _ (by simp), ev_scale, ev_lp, ev_line, ih, ev]

def times (b : Nat) (q : Poly) : Poly → Poly
  | [] => List.replicate q.length 0
  | a :: t => plus (scale a ((b :: q) ++ List.replicate t.length 0)) (0 :: times b q t)

@[simp] theorem len_times (b : Nat) (q p : Poly) :
    (times b q p).length = q.length + p.length := by
  induction p with
  | nil => simp [times]
  | cons i t ih =>
    rw [times, len_plus _ _ (by simp only [len_scale, List.length_append,
      List.length_cons, List.length_replicate, ih]; omega)]
    simp only [len_scale, List.length_append, List.length_cons, List.length_replicate]
    omega

theorem ev_times (x y b : Nat) (q p : Poly) :
    ev x y (times b q p) = ev x y p * ev x y (b :: q) := by
  induction p with
  | nil =>
    have hz := ev_pad x y [] q.length
    simpa [times, ev] using hz
  | cons i t ih =>
    rw [times, ev_plus _ _ _ _ (by simp only [len_scale, List.length_append,
      List.length_cons, List.length_replicate, len_times]; omega), ev_scale, ev_pad,
      ev_cons x y 0 _, ih, Nat.zero_mul, Nat.zero_add, ev_cons x y i _, Nat.add_mul]
    ac_rfl

def square : Poly → Poly
  | [] => []
  | b :: q => times b q (b :: q)

theorem ev_square (x y : Nat) (p : Poly) : ev x y (square p) = ev x y p ^ 2 := by
  cases p with
  | nil => rfl
  | cons b q => rw [square, ev_times, Nat.pow_two]

/-- Coefficientwise domination, strict at the last coefficient. -/
def below : Poly → Poly → Bool
  | [a], [b] => decide (a < b)
  | a :: p, b :: q => decide (a ≤ b) && below p q
  | _, _ => false

theorem strict (x y : Nat) (hy : 0 < y) (p q : Poly) (ok : below p q = true) :
    p.length = q.length ∧ ev x y p < ev x y q := by
  induction p generalizing q with
  | nil => simp [below] at ok
  | cons a p ih =>
    cases q with
    | nil => simp [below] at ok
    | cons b q =>
      have step (hle : a ≤ b) (hrec : below p q = true) :
          (a::p).length = (b::q).length ∧ ev x y (a::p) < ev x y (b::q) := by
        obtain ⟨he, hlt⟩ := ih q hrec
        simp only [List.length_cons, ev, he]
        exact ⟨True.intro, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hle)
          (Nat.mul_lt_mul_of_pos_left hlt hy)⟩
      cases p <;> cases q <;> simp only [below, Bool.and_eq_true, decide_eq_true_eq] at ok
      · simpa [ev] using ok
      · cases ok.2
      · cases ok.2
      · exact step ok.1 ok.2

/-- This theorem turns a Boolean coefficient check into a strict
    inequality for every natural pair, including the upper endpoint x = 0. -/
theorem interval (c d a b : Nat) (p rhs : Poly)
    (ok : below (change c d a b (square p)) (change c d a b rhs) = true)
    (x y : Nat) (hy : 0 < y) :
    ev (c*x+d*y) (a*x+b*y) p ^ 2 < ev (c*x+d*y) (a*x+b*y) rhs := by
  have h := (strict x y hy _ _ ok).2
  rw [ev_change, ev_change, ev_square] at h
  exact h
end TSP.Hom
