module
public import TSP.Parity.Credits
public import TSP.Parity.Jump

@[expose] public section
noncomputable section
namespace Fixture
open Finset
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
variable {c r e u : ℕ}

theorem ring_cap : ringCheck.Cap 4 := by unfold Box.Cap;decide +kernel
theorem street_cap : street.Cap 2 := by unfold Box.Cap;decide +kernel

def clash (p : Bool × Bool → ℕ) : ℕ :=
  if p (true,true)+p (true,false) = p (false,true)+p (false,false) then 1 else 0

def bill (v : Fin c → ℕ) (p : Fin c → ℕ) := ∑ i, (v i + 4*p i)

structure Account {I : Type} [Fintype I] (B : Box I c e) (f : Fin e → ℕ) (a : I → ℕ)
    (p : Fin c → ℕ) : Prop where
  even : ∀ i, Even (B.degree f a i)
  paid : ∀ i, B.degree f a i = 0 → 0 < p i
  openEnds : B.Exit f (fun _ => 1)
  clear : (∀ i, p i = 0) → B.Exit f a

theorem cubic_pay {f : Fin 9 → ℕ} {a : Bool × Bool → ℕ} {p : Fin 8 → ℕ}
    (h : Account checker f a p) :
    16 + 2*clash a ≤ bill (checker.degree f a) p := by
  let v := checker.degree f a
  have one (i) : 2 ≤ v i + 4*p i := by
    have g : Even (v i) := h.even i
    have t : v i = 0 → 0 < p i := h.paid i
    rw [Nat.even_iff] at g
    omega
  have base : 16 ≤ bill v p := by simpa [bill] using sum_le_sum (s:=univ) (fun i _ => one i)
  by_cases pay : 18 ≤ bill v p
  · exact le_trans (by unfold clash;split <;> decide) pay
  have eq (i) : v i = 2 ∧ p i = 0 := by
    have y : (∑ j ∈ univ.erase i, 2) ≤ ∑ j ∈ univ.erase i, (v j + 4*p j) :=
      sum_le_sum fun j _ => one j
    have g : Even (v i) := h.even i
    rw [Nat.even_iff] at g
    simp [card_erase_of_mem] at y
    unfold bill at pay
    rw [← add_sum_erase _ _ (mem_univ i)] at pay
    have := one i
    omega
  obtain ⟨b,rfl⟩ := check_pure (fun i => (eq i).1) (h.clear fun i => (eq i).2)
  have z : clash (choose b) = 0 := by cases b <;> decide +kernel
  rw [z]; exact base

theorem three_links (x y z : ℕ) (a : 0 < x+y) (b : 0 < y+z) (c : 0 < x+z)
    (d : (x+y)%2 = 0) (e : (y+z)%2 = 0) :
    3 ≤ x+y+z ∧ (x+y+z = 3 → x = 1 ∧ y = 1 ∧ z = 1) := by omega

theorem ring_price (x y z u v w i j P : ℕ)
    (a : 3 ≤ x+y+z ∧ (x+y+z = 3 → x = 1 ∧ y = 1 ∧ z = 1))
    (b : 3 ≤ u+v+w ∧ (u+v+w = 3 → u = 1 ∧ v = 1 ∧ w = 1))
    (live : 0 < P + (i+j)) (par : (x+u+i)%2 = 0) (par2 : (z+w+j)%2 = 0) :
    14 + 2*(if i = j then 1 else 0) ≤ 2*(x+(y+(z+(u+(v+w))))) + (i+j) + 4*P := by
  by_cases g : x+y+z = 3 ∧ u+v+w = 3
  · have := a.2 g.1
    have := b.2 g.2
    split <;> omega
  split <;> omega

theorem ring_pay {f : Fin 6 → ℕ} {a : Bool × Bool → ℕ} {p : Fin 6 → ℕ}
    (h : Account ringCheck f a p) :
    14 + 2*clash a ≤ bill (ringCheck.degree f a) p := by
  have cut (z : Fin 6 → Bool) {u} (a : z u = true) := Box.cut h.openEnds z a
  have a0 := cut ![false,false,true,false,false,false] (u:=2) rfl
  have a1 := cut ![false,false,false,true,false,false] (u:=3) rfl
  have a2 := cut ![false,false,true,true,false,false] (u:=2) rfl
  have b0 := cut ![false,false,false,false,true,false] (u:=4) rfl
  have b1 := cut ![false,false,false,false,false,true] (u:=5) rfl
  have b2 := cut ![false,false,false,false,true,true] (u:=4) rfl
  have d0 := Nat.even_iff.mp (h.even 0)
  have d1 := Nat.even_iff.mp (h.even 1)
  have d2 := Nat.even_iff.mp (h.even 2)
  have d3 := Nat.even_iff.mp (h.even 3)
  have d4 := Nat.even_iff.mp (h.even 4)
  have d5 := Nat.even_iff.mp (h.even 5)
  have t : 0 < (∑ i, p i) + ∑ i, a i := by
    by_contra! le
    have u : ∀ i, p i = 0 := by
      intro i;exact (sum_eq_zero_iff_of_nonneg (f:=p) (s:=univ) (fun _ _ => Nat.zero_le _)).mp
        (by omega) i (mem_univ _)
    have g : ∀ i, a i = 0 := by
      intro i;exact (sum_eq_zero_iff_of_nonneg (f:=a) (s:=univ) (fun _ _ => Nat.zero_le _)).mp
        (by omega) i (mem_univ _)
    have := h.clear u (fun _ => true) (fun _ _ => rfl) (by simp [g]) 0
    contradiction
  simp [Box.degree,Box.charge,UnitNet.pt,ringCheck,Fin.sum_univ_succ,Fintype.sum_prod_type]
    at a0 a1 a2 b0 b1 b2 d0 d1 d2 d3 d4 d5
  rw [bill,sum_add_distrib,← mul_sum,ringCheck.cost]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool] at t ⊢
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at t ⊢
  have m := three_links (f 0) (f 1) (f 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  have n := three_links (f 3) (f 4) (f 5) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ring_price _ _ _ _ _ _ _ _ _ m n t d0 d1
end Fixture
