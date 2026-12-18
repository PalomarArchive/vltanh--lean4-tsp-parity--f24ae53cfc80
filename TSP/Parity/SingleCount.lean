module
public import TSP.Parity.RealIntervals
public import TSP.Parity.BridgePoly

@[expose] public section
noncomputable section
namespace Single
open Finset
set_option maxHeartbeats 1800000

/-- The bit on the edge to the parent and the local exponents below it. -/
structure Data where
  bit : Bool
  pins : ℕ
  mix : ℕ
  ports : ℕ

def socket (u : Bool) : Data := ⟨u,u.toNat,0,0⟩
def port (u : Bool) : Data := ⟨u,0,0,u.toNat⟩
def split (a b c : Bool) : ℕ := if a = b ∧ b = c then 0 else 1
def fork (a b c : Data) : Data :=
  ⟨a.bit ^^ b.bit ^^ c.bit, a.pins + b.pins + c.pins,
    a.mix + b.mix + c.mix + split a.bit b.bit c.bit, a.ports + b.ports + c.ports⟩

variable {A B C : Type} {x z v : ℝ}
def graft (a : A → Data) (b : B → Data) (c : C → Data) (t : A × B × C) : Data :=
  fork (a t.1) (b t.2.1) (c t.2.2)

abbrev Leaf := Bool × Bool × Bool
abbrev Outer := Leaf × Leaf × Bool
abbrev Side := Outer × Bool × Bool
abbrev Middle := Side × Leaf × Bool
abbrev State := Side × Middle
def leaf : Leaf → Data := graft socket socket socket
def outer : Outer → Data := graft leaf leaf port
def side : Side → Data := graft outer socket socket
def middle : Middle → Data := graft side leaf port

def cost (x z v : ℝ) (a : Data) := x^a.pins * z^a.mix * v^a.ports
def entry (x z v : ℝ) (u : Bool) (a : Data) := if a.bit = u then cost x z v a else 0
def count [Fintype A] (x z v : ℝ) (a : A → Data) (u : Bool) :=
  ∑ s, entry x z v u (a s)

def price (x z v : ℝ) (s : State) :=
  if (side s.1).bit = (middle s.2).bit then cost x z v (side s.1) * cost x z v (middle s.2) else 0
def W (x z v : ℝ) := ∑ s, price x z v s

def sum0 (r : ℝ) (a b c : Bool → ℝ) :=
  a false*b false*c false + r*(a true*b true*c false +
    (a true*b false*c true + a false*b true*c true))
def sum1 (r : ℝ) (a b c : Bool → ℝ) :=
  a true*b true*c true + r*(a true*b false*c false +
    (a false*b true*c false + a false*b false*c true))

theorem entry_fork (a b c : Data) (u : Bool) :
    entry x z v u (fork a b c) =
      (if u then sum1 else sum0) z (fun i => entry x z v i a)
        (fun i => entry x z v i b) (fun i => entry x z v i c) := by
  cases u <;> cases ha : a.bit <;> cases hb : b.bit <;> cases hc : c.bit <;>
    simp [entry,cost,fork,ha,hb,hc,split,pow_add,sum0,sum1] <;> ring

theorem recurrence [Fintype A] [Fintype B] [Fintype C]
    (a : A → Data) (b : B → Data) (c : C → Data) (u : Bool) :
    count x z v (graft a b c) u =
      (if u then sum1 else sum0) z (count x z v a) (count x z v b) (count x z v c) := by
  unfold count
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,graft,entry_fork]
  cases u <;> simp only [Bool.false_eq_true,↓reduceIte,sum0,sum1,sum_add_distrib,
    ← mul_sum,← sum_mul]

theorem dot (x z v : ℝ) :
    W x z v = count x z v side false * count x z v middle false +
      count x z v side true * count x z v middle true := by
  unfold W count
  rw [Fintype.sum_prod_type]
  simp only [sum_mul]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  cases ha : (side a).bit <;> cases hb : (middle b).bit <;> simp [price,entry,ha,hb]
end Single
