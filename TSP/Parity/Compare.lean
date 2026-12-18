module
public import TSP.Parity.Close

@[expose] public section
noncomputable section
namespace Fixture
open Journey Weighted
set_option maxHeartbeats 1800000
variable {X : Type} {n m t D H p q k U : ℕ} {F : Star.Formula m n t}
  {cost : X → X → ℕ} {x y : X} {yes no : Prop}

def precision (p q H : ℕ) := 2*H*(p+q)+1

def Realizes (F : Star.Formula m n t) (D H U k : ℕ) (cost : X → X → ℕ) (x y : X) :=
  (∀ a, ∃ l, Order x y l ∧
    k*H*U*fare cost x l y ≤ k*D*m + 42*k*H*Star.violations F a + H*m) ∧
  (∀ l, Order x y l → ∃ a, k*D*m + 2*k*H*Star.violations F a ≤ k*H*U*fare cost x l y + H*m)

def Promise (F : Star.Formula m n t) (k : ℕ) (yes no : Prop) :=
  (yes → ∃ a, 42*k*Star.violations F a ≤ m) ∧
  (no → ∀ a, 21*k*m ≤ 42*k*Star.violations F a + m)

def Test (p q D H U k m : ℕ) (yes no : Prop) (cost : X → X → ℕ) (x y : X) :=
  Board.Separates p q (k*H*U) ((k*D+2*H)*m) yes no (Order x y) (fun l => fare cost x l y)

/-- A realization with explicit order costs gives the same comparison. (`prop:transfer`) -/
theorem transfer (hm : 0 < m) (eq : k = precision p q H) (ratio : p*D < q*(D+H))
    (source : Promise F k yes no) (r : Realizes F D H U k cost x y) :
    Test p q D H U k m yes no cost x y := by
  apply Board.gap
  · intro h
    obtain ⟨a,good⟩ := source.1 h
    obtain ⟨l,ord,c⟩ := r.1 a
    exact ⟨l,ord,by nlinarith only [c,Nat.mul_le_mul_left H good]⟩
  intro h l ord
  obtain ⟨a,c⟩ := r.2 _ ord
  have fail : k*m ≤ 2*k*Star.violations F a + m := by
    nlinarith only [source.2 h a,Nat.zero_le m]
  have lower : k*(D+H)*m ≤ k*H*U*fare cost x l y + 2*H*m := by
    nlinarith only [c,Nat.mul_le_mul_left H fail]
  have sep : p*(k*D+2*H)+2*H*q < q*(k*(D+H)) := by
    have a := Nat.mul_le_mul_left k (show p*D+1 ≤ q*(D+H) from ratio)
    have ke : 2*H*(p+q)+1 = k := eq.symm
    nlinarith only [ke,a]
  nlinarith only [Nat.mul_lt_mul_of_pos_right sep hm,Nat.mul_le_mul_left q lower]
end Fixture
