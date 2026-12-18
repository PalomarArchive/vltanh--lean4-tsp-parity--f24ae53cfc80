module
public import TSP.Parity.CheckRead

@[expose] public section
noncomputable section
namespace Fixture.Wiring
open Finset Journey UnitNet
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
variable {V E P L : Type} {n m k r u : ℕ} {G : Board.Shape V E P}
  {T : Board.Signed G k} {F : Star.Formula m n k} {w : Wiring T F L} {R : Row r u}
  {f : Road n m 9 u 0 V E P L → ℕ} {d : City n m 8 r 1 V L → ℕ}

variable [Fintype V] [Fintype E] [Fintype P] [Fintype L] [DecidableEq V] [DecidableEq L]
omit [Fintype V] [Fintype E] [Fintype P] [Fintype L] [DecidableEq V] [DecidableEq L] in
theorem hits (small : ∀ e, f e ≤ 1) (i : Fin m) :
    rp T F f i = taps (fun j => Board.hit T F (raw f) (i,j)) (f (endLink i)) := by
  funext j
  cases j with
  | none => rfl
  | some j =>
    simp only [rp,taps,Board.hit,Board.bit,slot]
    rw [Board.bit_eq,raw]
    exact (Nat.mod_eq_of_lt (Nat.lt_succ_of_le (small _))).symm

theorem failed (t : Tight (w.graph checker R middle) f d) (small : ∀ e, f e ≤ 1) (i : Fin m) :
    Star.bad (fun j => Board.hit T F (raw f) (i,j)) ≤
      (∑ j, d (row i j)) + (1 - f (endLink i)) := by
  have b := small (endLink i)
  unfold Star.bad
  apply TSP.Gadgets.deficit_one _ _ _ b
  intro z
  apply Nat.even_iff.mp
  apply row_parity R (fun a => f (rowLink i a))
  intro j
  have eq := t.1 (row i j)
  have h : d (row i j) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z j (mem_univ _)
  rw [w.degree,h,add_zero,row,incidence,hits small] at eq
  rw [eq]; exact even_two

theorem middle_loss (t : Tight (w.graph checker R middle) f d) (small : ∀ e, f e ≤ 1) :
    (∑ i, (1 - f (endLink i))) = ∑ l, ∑ j, d (stem l j) := by
  rw [← Equiv.sum_comp w.dup,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro l _
  have eq := t.1 (stem l 0)
  rw [w.degree,stem,incidence,mid] at eq
  simp only [sp] at eq
  rw [Fintype.sum_bool,Fin.sum_univ_one]
  simp only [stem] at *
  have := small (endLink (w.dup (l,true)))
  have := small (endLink (w.dup (l,false)))
  omega

variable [DecidableEq E] [DecidableEq P]
theorem jump_bound (i : Fin m) (tally : Board.Tally G) (full : Board.Full G)
    (sz : 3 ≤ Fintype.card (City n m 8 r 1 V L))
    (t : Tight (w.graph checker R middle) f d) :
    ∃ a, Star.violations F a ≤ ∑ v, d v := by
  have small := simple t sz
  refine ⟨_, (Board.round_cost T F (raw f) (fun x => ∑ v, ∑ j, d (check x v j)) ?_).trans ?_⟩
  · intro x
    exact (full _).trans (sum_le_sum fun v _ => check_deficit i x v tally t)
  have eq := sum_le_sum (s:=univ) (fun i _ => failed t small i)
  rw [sum_add_distrib,middle_loss t small] at eq
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,add_comm]
  simp only [Fintype.sum_prod_type,check,row,stem,Star.score] at eq ⊢
  exact Nat.add_le_add_left eq _
end Fixture.Wiring
