module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TSP.Barrier
open Real
set_option maxHeartbeats 800000

/-- Value and first moments of the exponents of a polynomial with nonnegative
    coefficients, evaluated at a pair of natural numbers. -/
structure Jet where
  n : ℕ
  u : ℕ
  v : ℕ

def Jet.add (a b : Jet) : Jet := ⟨a.n+b.n, a.u+b.u, a.v+b.v⟩
def Jet.mul (a b : Jet) : Jet :=
  ⟨a.n*b.n, a.u*b.n + a.n*b.u, a.v*b.n + a.n*b.v⟩

/-- The logarithmic supporting inequality, allowing zero polynomials. -/
inductive Plane (X Y : ℝ) : ℝ → Jet → Prop where
  | zero : Plane X Y 0 ⟨0,0,0⟩
  | pos {f : ℝ} {j : Jet} (hf : 0 < f) (hn : 0 < j.n)
      (le : j.u * X + j.v * Y ≤ j.n * (log f - log j.n)) : Plane X Y f j

namespace Plane
variable {X Y f g : ℝ} {a b : Jet}

theorem const (X Y : ℝ) (n : ℕ) : Plane X Y n ⟨n,0,0⟩ := by
  cases n
  · simpa using Plane.zero (X := X) (Y := Y)
  · exact pos (by positivity) (Nat.succ_pos _) (by simp)

theorem mul (h : Plane X Y f a) (k : Plane X Y g b) : Plane X Y (f*g) (a.mul b) := by
  cases h with
  | zero => simpa [Jet.mul] using (Plane.zero (X := X) (Y := Y))
  | pos hf ha pa =>
    cases k with
    | zero => simpa [Jet.mul] using (Plane.zero (X := X) (Y := Y))
    | pos hg hb pb =>
      apply pos (mul_pos hf hg) (Nat.mul_pos ha hb)
      simp only [Jet.mul, Nat.cast_mul, Nat.cast_add, log_mul hf.ne' hg.ne',
        log_mul (by positivity : (a.n : ℝ) ≠ 0) (by positivity : (b.n : ℝ) ≠ 0)]
      linarith only [mul_le_mul_of_nonneg_right pa (Nat.cast_nonneg (α := ℝ) b.n),
        mul_le_mul_of_nonneg_left pb (Nat.cast_nonneg (α := ℝ) a.n)]

private theorem tangent {f n t : ℝ} (hf : 0 < f) (hn : 0 < n) (ht : 0 < t) :
    n * (log f - log n) ≤ f*t - n*(1 + log t) := by
  have e := log_le_sub_one_of_pos (by positivity : 0 < f*t/n)
  rw [log_div (by positivity) hn.ne', log_mul hf.ne' ht.ne'] at e
  have := (le_div_iff₀ hn).mp (show log f + log t - log n + 1 ≤ f*t/n by linarith)
  linarith

theorem add (h : Plane X Y f a) (k : Plane X Y g b) : Plane X Y (f+g) (a.add b) := by
  cases h with
  | zero => simpa [Jet.add] using k
  | pos hf ha pa =>
    cases k with
    | zero => simpa [Jet.add] using (pos hf ha pa)
    | pos hg hb pb =>
      apply pos (add_pos hf hg) (Nat.add_pos_left ha _)
      simp only [Jet.add, Nat.cast_add]
      let t : ℝ := (a.n+b.n)/(f+g)
      have ht : 0 < t := by unfold t; positivity
      have et : log t = log (a.n+b.n : ℝ) - log (f+g) :=
        log_div (by positivity) (by positivity)
      have mt : (f+g)*t = a.n+b.n := mul_div_cancel₀ _ (by positivity)
      have i := tangent hf (by positivity : 0 < (a.n : ℝ)) ht
      have j := tangent hg (by positivity : 0 < (b.n : ℝ)) ht
      rw [et] at i j
      linarith only [pa,pb,i,j,mt]

end Plane

/-- Pair a positive-coefficient expression with its integer evaluation rule. -/
structure Form where
  eval : ℝ → ℝ → ℝ
  jet : ℕ → ℕ → Jet
  plane : ∀ {z v : ℝ} {i j : ℕ}, 0 < z → 0 < v → 0 < i → 0 < j →
    Plane (log z - log i) (log v - log j) (eval z v) (jet i j)

namespace Form

def const (n : ℕ) : Form := ⟨fun _ _ => n,fun _ _ => ⟨n,0,0⟩,
  fun _ _ _ _ => Plane.const _ _ n⟩

def z : Form := ⟨fun x _ => x,fun i _ => ⟨i,i,0⟩,
  fun hx _ hi _ => Plane.pos hx hi (by simp)⟩

def v : Form := ⟨fun _ y => y,fun _ j => ⟨j,0,j⟩,
  fun _ hy _ hj => Plane.pos hy hj (by simp)⟩

def add (a b : Form) : Form := ⟨fun x y => a.eval x y + b.eval x y,
  fun i j => (a.jet i j).add (b.jet i j),
  fun hx hy hi hj => (a.plane hx hy hi hj).add (b.plane hx hy hi hj)⟩

def mul (a b : Form) : Form := ⟨fun x y => a.eval x y * b.eval x y,
  fun i j => (a.jet i j).mul (b.jet i j),
  fun hx hy hi hj => (a.plane hx hy hi hj).mul (b.plane hx hy hi hj)⟩

def pow (a : Form) (n : ℕ) : Form :=
  Nat.rec (motive := fun _ => Form) (const 1) (fun _ r => mul r a) n

theorem eval_pow (a : Form) (n : ℕ) (x y : ℝ) :
    (a.pow n).eval x y = (a.eval x y)^n := by
  induction n with
  | zero => simp [pow, const]
  | succ n ih =>
    rw [pow_succ, ← ih]
    rfl

end Form
end TSP.Barrier
