module
public import TSP.Parity.BoardLower

@[expose] public section
noncomputable section
namespace Board
open Journey Finset
open Star (Chain lengthPaid need strand strand_cost strand_whole count3 eqPrice)
set_option maxHeartbeats 2200000
variable {V E P : Type} {n m k l bound : ℕ} {G : Shape V E P}
variable {T : Signed G k} {F : Star.Formula m n k} {d : Fin n → Bool}
  {D : Fin n → Finset (E ⊕ P)}

open scoped Classical in
def singles (T : Signed G k) (d : Fin n → Bool) (D : Fin n → Finset (E ⊕ P)) (i : Rails n E P) :=
  (T.sign i.2 == d i.1).toNat + 2*(if i.2 ∈ D i.1 then 1 else 0)

def strands (F : Star.Formula m n k) (d : Fin n → Bool) (l : ℕ) : Bundle n m V → Chain (l+1)
  | .inl _ => strand _ 1
  | .inr (.inl p) => strand _ (Star.lit F d p).toNat
  | .inr (.inr i) => strand _ (count3 fun j => Star.lit F d (i,j))

theorem single_bit (T : Signed G k) (d : Fin n → Bool) (D : Fin n → Finset (E ⊕ P))
    (x : Fin n) (e : E ⊕ P) :
    singles T d D (x,e) % 2 = (T.sign e == d x).toNat := by
  unfold singles
  simp only [Nat.add_mul_mod_self_left]
  cases (T.sign e == d x) <;> rfl

theorem single_port (T : Signed G k) (F : Star.Formula m n k) (d : Fin n → Bool)
    (D : Fin n → Finset (E ⊕ P)) :
    hit T F (singles T d D) = Star.lit F d := by
  funext p
  simp only [hit,bit,single_bit,T.polarity,Star.lit]
  cases d (F p).1 <;> cases (F p).2.1 <;> rfl

variable [Fintype V] [Fintype E] [Fintype P]

theorem single_count (h : Tally G) (T : Signed G k) (d : Fin n → Bool)
    (D : Fin n → Finset (E ⊕ P)) (x : Fin n) (v : V) (b : Bool) :
    cnt T (singles T d D) x v b = if b = d x then 2 else 0 := by
  unfold cnt
  simp_rw [single_bit]
  by_cases hb : b = d x
  · rw [ite_eq_left hb,← T.balanced b v]
    apply congrArg (fun f => G.load f v)
    funext e
    simp [← hb,Bool.toNat]
  rw [ite_eq_right hb]
  have z : (fun e => if T.sign e = b then (T.sign e == d x).toNat else 0) = fun _ => 0 := by
    funext e
    split
    · rename_i g; simp [g,hb]
    · rfl
  rw [z]
  have u := load_add h (fun _ => 0) (fun _ => 0) v
  simp only [zero_add] at u
  omega

theorem valid (h : Tally G) :
    legal T F (singles T d D) (strands F d l) := by
  refine ⟨?_,?_,?_⟩
  · intro x v b
    simp only [strands,strand,single_count h]; split <;> decide
  · intro p
    rw [single_port]
    simp only [strands,strand]
    cases Star.lit F d p <;> rfl
  · intro i
    have u (b : Bool) : b.toNat % 2 = b.toNat := by cases b <;> rfl
    simp only [strands,strand,u,Fin.sum_univ_three,count3]

theorem assign_cost (h : Tally G) (T : Signed G k) (F : Star.Formula m n k) (d : Fin n → Bool)
    (D : Fin n → Finset (E ⊕ P)) (l : ℕ) :
    cost T F (singles T d D) (strands F d l) =
      (l+1) * (baseline (Fintype.card V) n m + 2*Star.violations F d) +
        4*(l+1)*(∑ x, (D x).card) := by
  classical
  have both (x : Fin n) (v : V) :
      cnt T (singles T d D) x v true + cnt T (singles T d D) x v false = 2 := by
    rw [single_count h, single_count h]; cases d x <;> rfl
  have twice (x : Fin n) : (∑ e, singles T d D (x,e) / 2) = (D x).card := by
    have e : (D x).card = ∑ i, if i ∈ D x then 1 else (0:ℕ) := by simp
    rw [e]
    apply sum_congr rfl
    intro i _
    by_cases e : i ∈ D x <;> cases a : (T.sign i == d x) <;> simp [singles,e,a]
  have rowCost (t : Star.Triple) :
      (∑ j, (lengthPaid (strand (l+1) (t j).toNat) + (l+1)*(t j).toNat)) +
        2*lengthPaid (strand (l+1) (count3 t)) = (l+1)*(8+2*Star.bad t) := by
    have f (b : Bool) : need (b.toNat%2) = (if b then 1 else 2) := by cases b <;> rfl
    have g (i : ℕ) : need (i%2) = (if i%2 = 1 then 1 else 2) := by unfold need;split_ifs <;> omega
    rw [← Star.eqPrice_eq,eqPrice,sum_add_distrib]
    simp only [strand_cost,f,← mul_sum]
    rw [show (∑ j, (t j).toNat) = count3 t by rw [Fin.sum_univ_three]; rfl,g]
    ring
  unfold cost
  rw [single_port]
  simp only [strands,both,twice]
  simp_rw [rowCost]
  simp only [strand_cost,show need (1%2) = 1 from rfl,
    mul_one,sum_add_distrib,sum_const,card_univ,smul_eq_mul,Fintype.card_fin,
    ← mul_sum,baseline,Star.violations,Star.score]
  ring

/-- Connect the selected rails with one doubling per released region. (`lem:network`) -/
theorem upper (h : Tally G) (exit : Exits G) (T : Signed G k)
    (thin : ∀ b : Bool, Sparse G (fun e => T.sign e == b) (l+1) bound)
    (F : Star.Formula m n k) (d : Fin n → Bool) :
    ∃ f, Euler (graph T F l) f ∧ spend (graph T F l) f ≤
      (l+1) * (baseline (Fintype.card V) n m + 2*Star.violations F d) + 4*(n*bound) := by
  choose D serves pay using fun x => service exit (thin (d x))
  let r := singles T d D
  let c : Bundle n m V → Chain (l+1) := strands F d l
  have bit_eq (x : Fin n) : bit r x = fun e => T.sign e == d x := by
    funext e
    simp only [bit,r,single_bit]; cases T.sign e == d x <;> rfl
  have extra_eq (x : Fin n) : extra r x = D x := by
    classical
    ext i
    by_cases e : i ∈ D x <;> cases a : (T.sign i == d x) <;> simp [extra,r,singles,e,a]
  have j : Joined (frame T F l) r c := by
    apply joined_of_served
    · intro x; rw [bit_eq,extra_eq]; exact serves x
    · rintro (a|p|i) <;> exact strand_whole _
  refine ⟨counts r (fun b => (c b).mult), (mesh_iff (p:=c)).mpr
    ⟨(even_iff h).mpr (valid h),j⟩,?_⟩
  rw [cost_eq (c:=c) h,assign_cost h]
  have b := sum_le_sum (s:=univ) fun x _ => pay x
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at b
  rw [mul_assoc 4]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left 4 b)
end Board
