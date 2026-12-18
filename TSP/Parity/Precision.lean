module
public import TSP.Parity.JumpMetric

@[expose] public section
noncomputable section
namespace Fixture
open Finset
set_option maxHeartbeats 1700000
variable {k t d n m K : ℕ}

def block (K : ℕ) := 24*K
def enough (K : ℕ) := 12*block K*5^(2*block K)

theorem allowance (F : Star.Formula m n k) (pos : 0 < m)
    (hk : 0 < K) (big : enough K ≤ k) :
    K*(4*Routing.allowance n k (block K) m (block K)+16) ≤ m := by
  let g := block K
  have hg : 0 < g := by unfold g block; omega
  have sz := Star.size F
  have hn : 0 < n := by by_contra! u; simp [show n = 0 by omega] at sz; omega
  have z : 4 ≤ 4*5^(2*g)*n :=
    (Nat.le_mul_of_pos_right 4 (by positivity)).trans (Nat.le_mul_of_pos_right _ hn)
  have a : g*(n*(k/g)) ≤ k*n := by
    nlinarith only [Nat.mul_le_mul_right n (Nat.mul_div_le k g)]
  have b : g*(8*5^(2*g)*n+4) ≤ k*n := by
    change 12*g*5^(2*g) ≤ k at big
    nlinarith only [Nat.mul_le_mul_left g z,Nat.mul_le_mul_right n big]
  have c : g*(2*m/g) ≤ 2*m := Nat.mul_div_le _ _
  have bound : g*(Routing.allowance n k g m g + 4) ≤ 5*m := by
    unfold Routing.allowance
    nlinarith only [a,b,c,sz]
  change 24*K*(Routing.allowance n k (block K) m (block K) + 4) ≤ 5*m at bound
  nlinarith only [bound,Nat.zero_le m]

abbrev Couple (m t : ℕ) := Fin m × Fin t × Bool × Bool
def duplication (m t : ℕ) : (Couple m t × Bool) ≃ Fin (4*(2*t)*m) where
  toFun a := (Star.locate m (2*t)).symm (a.1.1,Star.dual t (a.1.2.1,a.2),a.1.2.2)
  invFun i :=
    let a := Star.locate m (2*t) i
    let b := (Star.dual t).symm a.2.1
    ((a.1,b.1,a.2.2),b.2)
  left_inv := by intro a; simp
  right_inv := by intro a; simp

def yes (A : Star.XOR m n d) (K : ℕ) := ∃ a, 42*K*Star.errors A a ≤ m
def no (A : Star.XOR m n d) (K : ℕ) := ∀ a, 21*K*m ≤ 42*K*Star.errors A a + m

theorem repeats {A : Star.XOR m n d} {F : Star.Formula (4*(2*t)*m) n k}
    (h : ∀ a, Star.violations F a = 4*(2*t)*Star.errors A a) :
    Promise F K (yes A K) (no A K) := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    rw [h,mul_left_comm]
    exact Nat.mul_le_mul_left _ ha
  intro u a
  rw [h,mul_left_comm (21*K),mul_left_comm (42*K),← mul_add]
  exact Nat.mul_le_mul_left _ (u a)
end Fixture
