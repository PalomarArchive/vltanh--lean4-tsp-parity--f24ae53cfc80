module
public import TSP.Parity.Envelope
public import TSP.Quantitative

@[expose] public section
noncomputable section
namespace TSP.Mix
open TSP.Hom TSP.Block TSP.Cert

private theorem substitute (u v : ℝ) (c a b : ℕ) (p : Poly) :
    value u v (change c c a b p) =
    value (c*u+c*v) (a*u+b*v) p := by
  have linePow (n : ℕ) : value u v (lp c c n) = (c*u+c*v)^n := by
    induction n with
    | zero => simp [lp, value]
    | succ n ih => rw [lp, value_line, ih, pow_succ']
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [change, value_plus _ _ _ _ (by simp), value_scale, linePow, value_line, ih, value]

def realMargin (p r : Poly) (x y : ℝ) : Prop :=
  32 * (value x y p ^ 2 * x^2) + y^2 * value x y r < 32 * (value x y r * x^2) ∧
  ∀ j : ℕ, (32 * (value x y p ^ 2 * x^2))^j ≤ ((32*x^2-y^2)*value x y r)^j

private theorem margin_of_below (c a b : ℕ) (p r : Poly)
    (eq : (square p).length = r.length)
    (ok : below (change c c a b (left p r)) (change c c a b (right r)) = true)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) :
    realMargin p r (c*u+c*v) (a*u+b*v) := by
  have h := value_lt hu hv _ _ ok
  rw [substitute, substitute] at h
  have hl : (scale 32 (padded (square p))).length = (shifted r).length := by
    simp [padded, shifted, eq]
  have sq (x y : ℝ) : value x y (square p) = value x y p ^ 2 := by
    rw [sq, ← value_mul]
    cases p <;> rfl
  have pad (x y : ℝ) (q : Poly) : value x y (padded q) = value x y q * x^2 :=
    value_pad x y q 2
  have shift (x y : ℝ) : value x y (shifted r) = y^2 * value x y r := by
    simp only [shifted, value, Nat.cast_zero, zero_mul, zero_add, pow_two, mul_assoc]
  rw [left, right, value_plus _ _ _ _ hl, value_scale, pad, sq, shift, value_scale, pad] at h
  push_cast at h
  exact ⟨h, fun j => pow_le_pow_left₀ (by positivity) (by linarith only [h]) j⟩

set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

/-- Lemma `lem:uniform`. Homogeneous comparisons at real coordinates. -/
theorem realIntervals (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) :
    realMargin treeLowP treeLowR (2*u+2*v) v ∧
    realMargin treeHighP treeHighR (2*u+2*v) (u+2*v) ∧
    realMargin starLowP starLowR (5*u+5*v) (3*v) ∧
    realMargin starHighP starHighR (5*u+5*v) (3*u+5*v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using margin_of_below 2 0 1 treeLowP treeLowR
      (by decide +kernel) (by decide +kernel) u v hu hv
  · simpa using margin_of_below 2 1 2 treeHighP treeHighR
      (by decide +kernel) (by decide +kernel) u v hu hv
  · simpa using margin_of_below 5 0 3 starLowP starLowR
      (by decide +kernel) (by decide +kernel) u v hu hv
  · simpa using margin_of_below 5 3 5 starHighP starHighR
      (by decide +kernel) (by decide +kernel) u v hu hv

end TSP.Mix
