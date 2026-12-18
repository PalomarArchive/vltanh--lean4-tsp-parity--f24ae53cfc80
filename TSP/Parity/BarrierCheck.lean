module
public import TSP.Parity.BarrierRate

@[expose] public section
noncomputable section
namespace TSP.Barrier
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

def corner (a d : ℕ) (b : Bool) : ℕ := if b then a+d else a-d

def bound (b : Bool) (n k t : ℕ) : Bool :=
  if b then n*k ≤ t && 25*t ≤ 25*(n*k)+n
  else t ≤ n*k && 25*(n*k) ≤ 25*t+n

def test (p q A B : ℕ) (i j : Bool) : Bool :=
  let a := corner A 10 i
  let b := corner B 100 j
  let w := (joint p q).jet a b
  let k := power p q
  2001 * (units p q * (a*b)^k) < 2000*w.n &&
    bound i w.n k w.u && bound j w.n k w.v

def tests (p q A B : ℕ) := ∀ i j, test p q A B i j = true

theorem check₄ : tests 1 0 66837 1056712 := by
  unfold tests
  decide +kernel

theorem check₄₆ : tests 85 24 66249 1054863 := by
  unfold tests
  decide +kernel

end TSP.Barrier
