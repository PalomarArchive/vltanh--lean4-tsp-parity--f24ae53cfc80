module
public import TSP.Parity.GraphicPlan
public import TSP.Parity.UnitAssign
public import TSP.Parity.Join

@[expose] public section
noncomputable section
namespace Fixture.Wiring
open Finset UnitNet Journey
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2400
variable {V E P L : Type} {n m k c r e u A B : ℕ} {G : Board.Shape V E P}
  {T : Board.Signed G k} {F : Star.Formula m n k}
  {C : Check c e} {R : Row r u}
  (w : Wiring T F L) (Z : Visit C A) (Y : Serve R B) (a : Fin n → Bool)

def fill : Road n m e u 3 V E P L → ℕ
  | .inl (x,i) => (T.sign i == a x).toNat
  | .inr (.inl i) => copies (bits F a i)
  | .inr (.inr (.inl (x,_,j))) => Z.use (a x) j
  | .inr (.inr (.inr (.inl (i,j)))) => Y.use (bits F a i) j
  | .inr (.inr (.inr (.inr (l,_)))) => copies (bits F a (w.dup (l,true)))

theorem fill_cp (x : Fin n) (v : V) : w.cp (w.fill Z Y a) x v = choose (a x) := by
  funext b
  simp [cp,rail,fill,w.pin.polarity,choose]

theorem fill_rp (i : Fin m) :
    rp T F (w.fill Z Y a) i = taps (bits F a i) (copies (bits F a i)) := by
  funext j
  cases j with
  | none => rfl
  | some j =>
    simp only [rp,slot,fill,taps,T.polarity,bits,Star.lit]
    cases (F (i,j)).2.1 <;> cases a (F (i,j)).1 <;> rfl

theorem fill_sp (same : Routing.RowsEqual w.mates F) (l : L) :
    w.sp (w.fill Z Y a) l = fun _ => copies (bits F a (w.dup (l,true))) := by
  funext b
  change copies (bits F a (w.dup (l,b))) = _
  cases b
  · exact congrArg copies (w.equal_bits a same l true)
  rfl

variable [Fintype V] [Fintype E] [Fintype P] [Fintype L]
  [DecidableEq V] [DecidableEq L]
theorem fill_even (same : Routing.RowsEqual w.mates F) (v : City n m c r 4 V L) :
    Even (deg (w.graph C R street) (w.fill Z Y a) v) := by
  rw [w.degree,Nat.even_iff]
  rcases v with ⟨x,v,j⟩|⟨i,j⟩|⟨l,j⟩
  · rw [incidence,w.fill_cp];exact Z.parity _ _
  · rw [incidence,w.fill_rp];exact Y.parity _ _
  rw [incidence,w.fill_sp _ _ _ same]
  have par : ∀ (t : Star.Triple) i, street.degree (fun _ => copies t)
      (fun _ => copies t) i % 2 = 0 := by decide +kernel
  exact par (bits F a (w.dup (l,true))) j

theorem fill_cost (same : Routing.RowsEqual w.mates F) :
    2*spend (w.graph C R street) (w.fill Z Y a) ≤
      baseline A (Fintype.card V*n) r m + B*Star.violations F a := by
  let f := w.fill Z Y a
  let N := w.graph C R street
  have ck (x) (v) : (∑ j, deg N f (check x v j)) = A := by
    unfold N f
    simp only [degree,check,incidence,fill_cp]
    rw [C.cost]
    have h : (∑ b, choose (a x) b) = 2 := by cases a x <;> decide +kernel
    rw [h]
    exact Z.price _
  have ro (i) : (∑ j, deg N f (row i j)) + 4*copies (bits F a i) ≤
      2*r+4+B*Star.bad (bits F a i) := by
    unfold N f
    simp only [degree,row,incidence,fill_rp]
    rw [R.cost,Fintype.sum_option]
    simp only [taps,rowLink,fill,Fin.sum_univ_three]
    have y := Y.price (bits F a i)
    unfold Star.count3 at y
    omega
  have st (l) : (∑ j, deg N f (stem l j)) =
      ∑ b, 4*copies (bits F a (w.dup (l,b))) := by
    unfold N f
    simp only [degree,stem,incidence,fill_sp _ _ _ _ same]
    rw [street.cost,Fintype.sum_bool,Fintype.sum_bool]
    have h : bits F a (w.dup (l,false)) = bits F a (w.dup (l,true)) := w.equal_bits a same l true
    simp [stemLink,fill,h];ring
  have stemPrice : (∑ l, ∑ j, deg N f (stem l j)) = ∑ i, 4*copies (bits F a i) := by
    rw [← Equiv.sum_comp w.dup,Fintype.sum_prod_type]
    exact sum_congr rfl (fun l _ => st l)
  have all : (∑ v, deg N f v) = (∑ x, ∑ v, ∑ j, deg N f (check x v j)) +
      ((∑ i, ∑ j, deg N f (row i j)) + ∑ l, ∑ j, deg N f (stem l j)) := by
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,check,row,stem]
  rw [← incidence_cost N (fun _ => rfl) f,all,stemPrice]
  simp_rw [ck]
  have h := sum_le_sum (s:=univ) fun i _ => ro i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum _ _ B] at h
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h ⊢
  change _ ≤ baseline _ _ _ _ + B * ∑ i, Star.bad (bits F a i)
  unfold baseline
  nlinarith only [h]

def flagged (_C : Check c e) (R : Row r u) (F : Star.Formula m n k) (a : Fin n → Bool) :
    Finset (City n m c r 4 V L) :=
  (errors F a).image (fun i => row i (R.port none))

omit [Fintype V] [Fintype E] [Fintype P] [Fintype L] in
theorem fill_pattern (z : City n m c r 4 V L → Bool)
    (st : Stable (w.graph C R street) (w.fill Z Y a) z)
    (clean : ∀ v ∈ flagged C R F a, z v = false) :
    w.Pattern C R a z := by
  refine ⟨?_,?_,?_⟩
  · intro x v j
    exact Z.linked (a x) (fun t => z (check x v t))
      (fun i => st (checkLink x v i)) j (C.port (true,true))
  · intro l b j
    have h := st (endLink (w.dup (l,b))) (by simp [endLink,fill,copies])
    simp only [endLink,graph,link,Equiv.symm_apply_apply] at h
    rw [h]
    have a0 := st (stemLink l 0) (by simp [stemLink,fill,copies])
    have a1 := st (stemLink l 1) (by simp [stemLink,fill,copies])
    have a2 := st (stemLink l 2) (by simp [stemLink,fill,copies])
    simp [graph,link,stemLink,street] at a0 a1 a2
    generalize street.port b = i
    fin_cases i <;> fin_cases j <;> grind
  intro i
  have stable : R.Fixed (Y.use (bits F a i)) (fun j => z (row i j)) := fun j => st (rowLink i j)
  by_cases y : Star.bad (bits F a i) = 0
  · apply ends_ok _ (Y.good _ y) stable
    intro j
    have par := Y.parity (bits F a i) j
    rw [copies,y,add_zero] at par
    exact Nat.even_iff.mpr par
  apply ends_zero
  intro j
  exact (Y.bad _ y _ stable j (R.port none)).trans (clean _ (mem_image.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,y⟩,rfl⟩))

include Z Y in
theorem graphic_upper {b} (same : Routing.RowsEqual w.mates F)
    (lim : Routing.Limited w.mates T F b) (full : Joined (w.graph C R street) (fun _ => 1))
    (root : City n m c r 4 V L) :
    ∃ g, Euler (w.graph C R street) g ∧ 2*spend (w.graph C R street) g ≤
      baseline A (Fintype.card V*n) r m + (B+4)*Star.violations F a + 4*b := by
  have pack := limited lim (f:=w.fill Z Y a) (a:=a)
    (fun x i t => by simp [rail,fill,t]) (flagged C R F a) (w.fill_pattern Z Y a)
  obtain ⟨g,eu,c⟩ := connect root (fun _ => rfl) full pack (w.fill_even Z Y a same)
  have le : (flagged (V:=V) (L:=L) C R F a).card ≤ Star.violations F a :=
    card_image_le.trans_eq (count_errors _ _)
  refine ⟨g,eu,?_⟩
  nlinarith only [le,c,w.fill_cost Z Y a same]
end Fixture.Wiring
