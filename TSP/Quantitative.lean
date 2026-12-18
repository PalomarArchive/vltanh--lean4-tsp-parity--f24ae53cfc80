module

public import TSP.Intervals

@[expose] public section

/-! A quantitative strengthening of both polynomial certificates.
On the common-denominator scale, the relative deficit is at least
(numerator/denominator)² / 32. No compactness choice is needed. -/
namespace TSP.Hom

def padded (p : Poly) : Poly := p ++ [0,0]
def shifted (p : Poly) : Poly := 0 :: 0 :: p
def left (p r : Poly) := plus (scale 32 (padded (square p))) (shifted r)
def right (r : Poly) := scale 32 (padded r)

theorem ev_padded (x y : Nat) (p : Poly) :
    ev x y (padded p) = ev x y p * x^2 := ev_pad x y p 2
theorem ev_shifted (x y : Nat) (p : Poly) :
    ev x y (shifted p) = y^2 * ev x y p := by
  simp only [shifted, ev, Nat.zero_mul, Nat.zero_add, Nat.pow_two, Nat.mul_assoc]

def margin (p r : Poly) (x y : Nat) : Prop :=
  32 * (ev x y p ^ 2 * x^2) + y^2 * ev x y r < 32 * (ev x y r * x^2)

theorem explicit_bound (c a b : Nat) (p r : Poly)
    (eq : (square p).length = r.length)
    (ok : below (change c c a b (left p r)) (change c c a b (right r)) = true)
    (x y : Nat) (hy : 0 < y) : margin p r (c*x+c*y) (a*x+b*y) := by
  have h := (strict x y hy _ _ ok).2
  rw [ev_change, ev_change] at h
  have hl : (scale 32 (padded (square p))).length = (shifted r).length := by
    simp [padded, shifted, eq]
  unfold left right at h
  rw [ev_plus _ _ _ _ hl, ev_scale, ev_padded, ev_square, ev_shifted, ev_scale, ev_padded] at h
  exact h
end TSP.Hom

namespace TSP.Cert
open TSP.Hom
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

theorem treeLowMargin (x y : Nat) (hy : 0 < y) :
    margin treeLowP treeLowR (2*x+2*y) (0*x+1*y) :=
  explicit_bound 2 0 1 _ _ (by decide +kernel) (by decide +kernel) x y hy

theorem treeHighMargin (x y : Nat) (hy : 0 < y) :
    margin treeHighP treeHighR (2*x+2*y) (1*x+2*y) :=
  explicit_bound 2 1 2 _ _ (by decide +kernel) (by decide +kernel) x y hy

theorem starLowMargin (x y : Nat) (hy : 0 < y) :
    margin starLowP starLowR (5*x+5*y) (0*x+3*y) :=
  explicit_bound 5 0 3 _ _ (by decide +kernel) (by decide +kernel) x y hy

theorem starHighMargin (x y : Nat) (hy : 0 < y) :
    margin starHighP starHighR (5*x+5*y) (3*x+5*y) :=
  explicit_bound 5 3 5 _ _ (by decide +kernel) (by decide +kernel) x y hy
end TSP.Cert
