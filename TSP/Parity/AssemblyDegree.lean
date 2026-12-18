module
public import TSP.Parity.Assembly

@[expose] public section
noncomputable section
namespace Fixture.Wiring
open Finset Journey UnitNet
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 2048
variable {V E P L : Type} {n m k c r s e u h : ℕ} {G : Board.Shape V E P}
  {T : Board.Signed G k} {F : Star.Formula m n k}
  (w : Wiring T F L) (C : Check c e) (R : Row r u) (S : Stem s h)
  (f : Road n m e u h V E P L → ℕ)

def incidence : City n m c r s V L → ℕ
  | .inl (x,v,j) => C.degree (fun i => f (checkLink x v i)) (w.cp f x v) j
  | .inr (.inl (i,j)) => R.degree (fun a => f (rowLink i a)) (rp T F f i) j
  | .inr (.inr (l,j)) => S.degree (fun a => f (stemLink l a)) (w.sp f l) j

variable [Fintype V] [Fintype E] [Fintype P] [Fintype L]
  (z : City n m c r s V L → ℕ)

omit [Fintype L] in
theorem rail_sum :
    (∑ a : Board.Rails n E P, f (.inl a) *
      (z (w.link C R S (.inl a)).1 + z (w.link C R S (.inl a)).2)) =
      (∑ x, ∑ v, ∑ b, w.cp f x v b * z (check x v (C.port b))) +
      ∑ i, ∑ j, rp T F f i (some j) * z (row i (R.port (some j))) := by
  let D := F.trans (Equiv.prodCongr (Equiv.refl _) T.slots)
  have right :
      (∑ x, ∑ p, f (rail x (.inr p)) *
        z (row (literal (T:=T) (F:=F) p x).1 (R.port (some (literal (T:=T) (F:=F) p x).2)))) =
      ∑ i, ∑ j, rp T F f i (some j) * z (row i (R.port (some j))) := by
    rw [← Fintype.sum_prod_type',← Equiv.sum_comp D]
    simp [D,rp,slot,literal,rail,Fintype.sum_prod_type]
  have left (x : Fin n) :
      (∑ v, ∑ b, w.cp f x v b * z (check x v (C.port b))) =
      ∑ p, f (rail x (Board.line p)) * z (w.contact C x p) := by
    rw [← Fintype.sum_prod_type',← Equiv.sum_comp w.pin.atPin]
    simp [contact,cp,Board.Sockets.wire]
  rw [← right]
  simp_rw [left]
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_bool,link,rail,Board.line,
    mul_add,sum_add_distrib]
  omega

theorem total : ends (w.graph C R S) f z = ∑ x, w.incidence C R S f x * z x := by
  have eq :
      (∑ i, f (endLink i) * z (stem (w.dup.symm i).1 (S.port (w.dup.symm i).2))) =
      ∑ l, ∑ b, w.sp f l b * z (stem l (S.port b)) := by
    rw [← Equiv.sum_comp w.dup]
    simp [sp,Fintype.sum_prod_type]
  rw [ends,graph,Fintype.sum_sum_type,w.rail_sum C R S f z]
  conv_rhs =>
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,incidence]
  have a (x) (v) := C.total (fun i => f (checkLink x v i)) (w.cp f x v) (fun j => z (check x v j))
  have b (i) := R.total (fun j => f (rowLink i j)) (rp T F f i) (fun j => z (row i j))
  have d (l) := S.total (fun i => f (stemLink l i)) (w.sp f l) (fun j => z (stem l j))
  simp only [check,row,stem] at a b d
  simp_rw [a,b,d]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,Box.charge,
    link,rp,mul_add,sum_add_distrib,check,row,stem,endLink,checkLink,rowLink,stemLink] at eq ⊢
  omega

variable [DecidableEq V] [DecidableEq L]
theorem degree (v : City n m c r s V L) :
    deg (w.graph C R S) f v = w.incidence C R S f v := by
  rw [deg,w.total]
  simp [pt,mul_ite]

theorem cap {b : ℕ} (hc : C.Cap b) (hr : R.Cap b) (hs : S.Cap b)
    (v : City n m c r s V L) :
    deg (w.graph C R S) (fun _ => 1) v ≤ b := by
  rw [w.degree]
  rcases v with ⟨x,y,i⟩|⟨a,i⟩|⟨l,i⟩
  · exact hc _
  · have t : rp T F (fun _ : Road n m e u h V E P L => 1) a = fun _ => 1 := by
      funext j; cases j <;> rfl
    rw [incidence,t]
    exact hr _
  exact hs _

end Fixture.Wiring
