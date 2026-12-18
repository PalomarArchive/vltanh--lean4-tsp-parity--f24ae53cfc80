module
public import TSP.Parity.Projection

@[expose] public section
noncomputable section
namespace Star
open Finset
set_option maxHeartbeats 2000000
variable {L k m n B : ℕ}

def strand (L z : ℕ) : Chain L :=
  ⟨fun _ => need (z%2), z%2, by omega, fun _ => by unfold need; split <;> omega,
    fun i _ e => by unfold need at e; split at e <;> omega⟩

theorem strand_whole (z : ℕ) : Whole (strand L z) := by
  intro i; simp only [strand,need]; split <;> omega
theorem strand_cost (z : ℕ) : lengthPaid (strand L z) = L * need (z%2) := by
  simp [lengthPaid,strand]

def liftFlow (L : ℕ) (T : Template k) (F : Formula m n k) (a : Fin n → Label k)
    (D : Fin n → Finset (Link k)) : Flow n m k L where
  bits := a
  extra x e := if e ∈ D x then 1 else 0
  check x v b := strand L (if b then 1 else 1+loadAt T (a x) v true)
  arm p := strand L (singles T F a p).toNat
  stem i := strand L (count3 fun j => singles T F a (i,j))

theorem lift_even (T : Template k) (F : Formula m n k) {a : Fin n → Label k}
    (ok : ∀ x, Legal T (a x)) (D : Fin n → Finset (Link k)) :
    EvenFlow T F (liftFlow L T F a D) := by
  refine ⟨fun x => (ok x).1,?_,?_,?_⟩
  · intro x v b
    have := (ok x).2 v
    cases b <;> simp only [liftFlow,strand,Bool.false_eq_true,↓reduceIte] <;> omega
  · intro p
    change (singles T F a p).toNat % 2 = (singles T F a p).toNat
    cases singles T F a p <;> rfl
  · intro i
    have u (b : Bool) : b.toNat % 2 = b.toNat := by cases b <;> rfl
    simp only [liftFlow,strand,u,Fin.sum_univ_three,count3]

theorem lift_cost (T : Template k) (F : Formula m n k) (a : Fin n → Label k)
    (D : Fin n → Finset (Link k)) (hd : ∀ x, (D x).card ≤ components T (a x)) :
    networkCost T F (liftFlow L T F a D) ≤ L * bill T F a := by
  let w := liftFlow L T F a D
  have hc (x : Fin n) (v : V k) : checkerCost T w x v = L * price T (a x) v := by
    have f (i : ℕ) : need ((1+i)%2) = 1 + i%2 := by unfold need;split <;> omega
    simp only [checkerCost,w,liftFlow,strand_cost,Bool.false_eq_true,↓reduceIte,f,
      price,localPrice,show need (1%2) = 1 from rfl]
    ring
  have hr (i : Fin m) : rowCost T F w i = L * eqPrice (fun j => singles T F a (i,j)) := by
    have f (b : Bool) : need (b.toNat%2) = (if b then 1 else 2) := by cases b <;> rfl
    have g (i : ℕ) : need (i%2) = (if i%2 = 1 then 1 else 2) := by unfold need;split_ifs <;> omega
    simp only [rowCost,w,liftFlow,strand_cost,f,eqPrice,←mul_sum]
    rw [g]; ring
  have de (x : Fin n) : ∑ e, w.extra x e = (D x).card := by
    simp [w,liftFlow]
  rw [networkCost,bill,mul_add,mul_sum,mul_sum]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro x _
    rw [variablePrice,mul_add,←mul_assoc L 4,mul_comm L 4,de,mul_sum]
    exact Nat.add_le_add (sum_le_sum fun v _ => (hc x v).le) (Nat.mul_le_mul_left _ (hd x))
  · exact sum_le_sum fun i _ => (hr i).le

theorem expand (L : ℕ) (T : Template k) (F : Formula m n k) (a : Fin n → Label k)
    (ok : ∀ x, Legal T (a x)) : ∃ w : Flow n m k L,
      EvenFlow T F w ∧ Spanning T F w ∧ networkCost T F w ≤ L * bill T F a := by
  choose D serve pay using fun x => service_upper T (a x)
  refine ⟨liftFlow L T F a D,lift_even T F ok D,?_,lift_cost T F a D pay⟩
  apply spanning_of_served _ (fun _ _ _ => strand_whole _) (fun _ => strand_whole _)
    (fun _ => strand_whole _)
  intro x
  have h : doubles (liftFlow L T F a D) x = D x := by
    ext e
    rw [doubles,mem_filter]; by_cases h : e ∈ D x <;> simp [liftFlow,h]
  rw [h]
  exact serve x

/-- **Network bound** (`lem:network`). Disjoint closed sets bound the cost of joining components. -/
theorem upper (L : ℕ) {T : Template k} (h : Thin T.π B)
    (F : Formula m n k) (d : Fin n → Bool) : ∃ w : Flow n m k L,
    EvenFlow T F w ∧ Spanning T F w ∧
    B * networkCost T F w ≤ L * (B * (80*m + 2*violations F d) + 6*m) := by
  obtain ⟨a,ok,cost⟩ := complete h F d
  obtain ⟨w,he,hs,u⟩ := expand L T F a ok
  refine ⟨w,he,hs, (Nat.mul_le_mul_left B u).trans ?_⟩
  rw [mul_left_comm B L]
  exact Nat.mul_le_mul_left L cost
end Star
