module
public import TSP.Parity.Precision

@[expose] public section
noncomputable section
namespace Fixture
open UnitNet Star.BoardModel Journey Finset
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 3600
variable {n m k r u d t D K p q b : ℕ} {R : Row r u}

def Degree {X : Type} (dist : X → X → ℕ) (len b : ℕ) :=
  ∀ v, ∃ A : Finset X, A.card ≤ b ∧ ∀ y, dist v y = len → y ∈ A

theorem degree_two {X E : Type} [DecidableEq X] [Fintype E] (N : Net X E)
    (cap : ∀ x, deg N (fun _ => 1) x ≤ b) : Degree (two N) 1 b := by
  classical
  intro v
  obtain ⟨A,h,z⟩ := neighbors N v
  refine ⟨A,h.trans (cap v),fun y c => z y ?_⟩
  unfold two at c
  split_ifs at c <;> first | contradiction | assumption

def PairTest {X : Type} [Fintype X] (p q D b K m : ℕ) (Y N : Prop) (dist : X → X → ℕ) :=
  Metric dist ∧ (∀ x y, dist x y ≤ 2) ∧ Degree dist 1 b ∧
  4*Fintype.card X = D*m ∧ 3 ≤ Fintype.card X ∧
  ∀ x y, Test p q D 1 4 K m Y N dist x y

theorem star_size {L : Type} [Fintype L] {s : Star.Template k} {F : Star.Formula m n k}
    (w : Wiring (signing s) F L) (r : ℕ) :
    4*Fintype.card (City n m 8 r 1 (Star.V k) L) = (386+4*r)*m := by
  have balance := Star.size F
  have eq := Fintype.card_congr w.dup
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at eq
  simp only [City,Star.V,Star.I,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_option]
  nlinarith only [balance,eq]

def JumpReduction (p q b : ℕ) (R : Row r u) :=
  let K := precision p q 1
  ∀ d, 0 < d → ∀ N : ℕ, ∃ t > N, ∃ s : Star.Template (2*((2*t)*d)),
    ∀ {m n}, 0 < m → ∀ A : Star.XOR m n d,
    ∃ F : Star.Formula (4*(2*t)*m) n (2*((2*t)*d)),
    ∃ w : Wiring (signing s) F (Couple m t),
      Routing.Aligned F (Star.balanceXOR A (2*t)) ∧ w.dup = duplication m t ∧
      PairTest p q (386+4*r) b K (4*(2*t)*m) (yes A K) (no A K) (two (w.graph checker R middle))

theorem jump_reduction (Y : Cover R) (hr : r ≤ 6) (hb : 3 ≤ b) (cap : R.Cap b)
    (p q : ℕ) (ratio : p*(386+4*r) < q*(386+4*r+1)) : JumpReduction p q b R := by
  let K := precision p q 1
  have hk : 0 < K := Nat.zero_lt_succ _
  have bg : 0 < block K := by unfold block;omega
  obtain ⟨j,good⟩ := Star.signed_rich (block K)
  intro d hd N
  let t := j+enough K+N+1
  have hi : t ≤ (2*t)*d := le_trans (by omega) (Nat.le_mul_of_pos_right (2*t) hd)
  obtain ⟨s,g,_,_,thin⟩ := good ((2*t)*d) (by unfold t at *;omega)
  obtain ⟨pin⟩ := Board.sockets (tally s.π) (signing s)
  refine ⟨t,by unfold t;omega,s,?_⟩
  intro m n hm A
  obtain ⟨F,aligned,_,score,lim⟩ := Routing.placement (tally s.π) (signing s) bg bg (sparse thin) A
  let w : Wiring (signing s) F (Couple m t) := ⟨pin,duplication m t⟩
  have eq : w.mates = Routing.duplicates m t := by rfl
  rw [← eq] at lim
  have base := star_size w r
  have pos : 0 < 4*(2*t)*m := by unfold t;positivity
  have sz : 3 ≤ Fintype.card (City n (4*(2*t)*m) 8 r 1 (Star.V (2*((2*t)*d))) (Couple m t)) := by
    nlinarith only [base,pos,Nat.zero_le (r*(4*(2*t)*m))]
  refine ⟨F,w,aligned,rfl,metric _,bounded _,degree_two _ ?_,base,sz,fun x y => ?_⟩
  · apply w.cap
    · exact fun j => (check_cap j).trans hb
    · exact cap
    intro i
    rw [mid]; omega
  apply transfer pos rfl ratio (repeats (A:=A) score)
  exact Wiring.jump_realization ⟨0,pos⟩ (tally s.π) (full g) Y hr lim sz base
    (allowance F pos hk (by unfold t at *;omega)) _ _

/-- Two distances with unit degree at most four below 403/402. (`prop:restricted`) -/
theorem jump_four (p q : ℕ) (h : 402*p < 403*q) : JumpReduction p q 4 clique :=
  jump_reduction plan4 (by decide) (by decide) cap4 _ _ (by omega)

/-- Two distances with unit degree at most three below 411/410. (`prop:restricted`) -/
theorem jump_three (p q : ℕ) (h : 410*p < 411*q) : JumpReduction p q 3 cubic :=
  jump_reduction plan6 (by decide) (by decide) cap6 _ _ (by omega)
end Fixture
