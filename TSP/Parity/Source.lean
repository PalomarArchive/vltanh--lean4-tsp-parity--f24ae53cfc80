module
public import TSP.Parity.Gap

@[expose] public section
noncomputable section
namespace Star
open Finset
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1024
variable {m n D t : ℕ}

theorem same_score : ∀ (b x y : Bool) (u : Triple),
    bad (fun j => decide (u j = pattern b x y j)) = miss b u := by decide +kernel

theorem score_balance (A : XOR m n D) (t : ℕ) (d : Fin n → Bool) :
    violations (balanceXOR A t) d = 4*t*errors A d := by
  let f (q : Copies m t) := miss (A.rhs q.1) (fun j => d (A.occ (q.1,j)).1)
  have eq : violations (balanceXOR A t) d = ∑ i, f (locate m t i) := by
    unfold violations score
    apply sum_congr rfl
    intro i _
    exact same_score (A.rhs (locate m t i).1) (locate m t i).2.2.1 (locate m t i).2.2.2
      (fun j => d (A.occ ((locate m t i).1,j)).1)
  rw [eq,Equiv.sum_comp,Fintype.sum_prod_type,errors,mul_sum]
  apply sum_congr rfl;intro i _
  simp only [f,Fintype.card_prod,Fintype.card_bool,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]
  ring

theorem source_gap (p q : ℕ) (hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    ∃ r : ℕ, 3 ≤ r ∧ p*(80*r+8) + 108*q < q*(81*r) ∧
    ∀ D : ℕ, 0 < D → ∃ t : ℕ, 0 < t ∧ ∃ T : Template (2*(t*D)),
    ∀ {m n : ℕ} (A : XOR m n D),
      (∀ d, violations (balanceXOR A t) d = 4*t*errors A d) ∧
      ((∃ d, r*errors A d ≤ m) → ∃ w : Flow n (4*t*m) (2*(t*D)) r,
        EvenFlow T (balanceXOR A t) w ∧ Spanning T (balanceXOR A t) w ∧
        networkCost T (balanceXOR A t) w ≤ (80*r+8)*(4*t*m)) ∧
      ((∀ d, r*m ≤ 2*r*errors A d + 2*m) → ∀ w : Flow n (4*t*m) (2*(t*D)) r,
        EvenFlow T (balanceXOR A t) w → Spanning T (balanceXOR A t) w →
        81*r*(4*t*m) ≤ networkCost T (balanceXOR A t) w + 108*(4*t*m)) := by
  obtain ⟨r,hr,sep,K,h⟩ := network_gap p q hp hq ratio
  refine ⟨r,hr,sep,fun D hd => ?_⟩
  let t := K+1
  have tpos : 0 < t := by unfold t; omega
  obtain ⟨T,_,_,_,_,gap⟩ := h (t*D) (le_trans (by unfold t;omega) (Nat.le_mul_of_pos_right t hd))
  refine ⟨t,tpos,T,?_⟩
  intro m n A
  refine ⟨score_balance A t,?_,?_⟩
  · rintro ⟨d,y⟩
    apply (gap (balanceXOR A t)).1
    refine ⟨d,?_⟩
    rw [score_balance,mul_left_comm r (4*t)]
    exact Nat.mul_le_mul_left _ y
  · intro no
    apply (gap (balanceXOR A t)).2
    intro d
    rw [score_balance,mul_left_comm r (4*t),mul_left_comm (2*r) (4*t),
      mul_left_comm 2 (4*t),← mul_add]
    exact Nat.mul_le_mul_left _ (no d)
end Star
