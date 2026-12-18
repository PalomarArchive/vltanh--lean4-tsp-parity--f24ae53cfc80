module
public import TSP.Parity.GraphicRead

@[expose] public section
noncomputable section
namespace Fixture
open Finset Journey UnitNet
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2400
variable {V E P L : Type} {n m k c r e u A : ℕ} {G : Board.Shape V E P}
  {T : Board.Signed G k} {F : Star.Formula m n k} {w : Wiring T F L}
  {C : Check c e} {R : Row r u}
  {f : Road n m e u 3 V E P L → ℕ} {p : City n m c r 4 V L → ℕ}

def Base (C : Check c e) (A : ℕ) :=
  ∀ f a p, Account C f a p → A + 2*clash a ≤ bill (C.degree f a) p

def baseline (A J r m : ℕ) := A*J+(2*r+4)*m

namespace Wiring
variable [Fintype V] [Fintype E] [Fintype P] [Fintype L]
  [DecidableEq V] [DecidableEq L]

theorem row_bill (l : L)
    (ev : ∀ i, Even (deg (w.graph C R street) (trim f) i))
    (paid : Paid (w.graph C R street) (trim f) (stem l 0) p) (i : Fin m) :
    2*r+4 + 2*Star.bad (fun j => Board.hit T F (raw f) (i,j)) + f (endLink i) ≤
    (∑ j, (deg (w.graph C R street) (trim f) (row i j) + 4*p (row i j))) +
      toll (f (endLink i)) := by
  simp_rw [row_degrees]
  apply row_pay
  · intro j;rw [← row_degrees (w:=w) (C:=C)];exact ev _
  intro j z
  apply isolated paid _ (by simp [row,stem])
  rw [row_degrees]
  exact z

theorem stem_bill (i : Fin m) (eu : Euler (w.graph C R street) f)
    (ev : ∀ x, Even (deg (w.graph C R street) (trim f) x))
    (p : City n m c r 4 V L → ℕ) :
    (∑ j, toll (f (endLink j))) ≤
      (∑ l, ∑ j, (deg (w.graph C R street) (trim f) (stem l j) + 4*p (stem l j))) +
      ∑ j, f (endLink j) := by
  have a (l : L) :
      (∑ b, toll (w.sp f l b)) ≤
        (∑ j, (deg (w.graph C R street) (trim f) (stem l j) + 4*p (stem l j))) +
        ∑ b, w.sp f l b := by
    apply le_trans (street_pay _ (stem_exit i l eu))
    · apply Nat.add_le_add_right
      apply sum_le_sum
      intro j _
      rw [w.degree]
      exact Nat.le_add_right _ _
    intro j
    have h := ev (stem l j)
    rw [w.degree] at h
    exact h
  have h := sum_le_sum (s:=univ) (fun l _ => a l)
  rw [sum_add_distrib] at h
  rw [← Equiv.sum_comp w.dup (fun j => toll (f (endLink j))),
    ← Equiv.sum_comp w.dup (fun j => f (endLink j)),Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact h

theorem graphic_lower (i : Fin m) (l : L) (tally : Board.Tally G) (good : Board.Good G)
    (base : Base C A) (eu : Euler (w.graph C R street) f) :
    ∃ a, baseline A (Fintype.card V*n) r m + 2*Star.violations F a ≤ 2*spend (w.graph C R street) f := by
  let N := w.graph C R street
  let z : Road n m e u 3 V E P L → ℕ
    | .inl i => f (.inl i) / 2
    | .inr _ => 0
  obtain ⟨ev,p,paid,t⟩ := strip (G:=N) (g:=trim f) (fun _ => rfl) (stem l 0) eu z
    (by rintro (i|i) <;> simp [trim,z,Nat.mod_add_div])
  obtain ⟨a,decode⟩ := decoded tally good ev
  have part (x) (v) :
      A + 2*clash (w.cp (trim f) x v) ≤ ∑ j, (deg N (trim f) (check x v j) + 4*p (check x v j)) := by
    unfold N; simp_rw [degree]
    exact base _ _ _ (account x v eu ev paid)
  have checkPay := sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) (fun v _ => part x v))
  have rowPay := sum_le_sum (s:=univ) fun j _ => row_bill l ev paid j
  have stemPay := stem_bill i eu ev p
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at checkPay rowPay
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at t
  simp only [Fintype.sum_prod_type,sum_add_distrib,← mul_sum,check,row,stem,N,Star.score]
    at checkPay rowPay stemPay t decode
  refine ⟨a,?_⟩
  unfold baseline
  nlinarith only [checkPay,rowPay,stemPay,t,decode]
end Wiring
end Fixture
