module
public import TSP.Parity.GraphicLocal

@[expose] public section
noncomputable section
namespace Fixture
open Finset
set_option maxHeartbeats 2200000
variable {r u : ℕ}

def toll (v : ℕ) := if v%2 = 1 then 5 else 8

theorem row_pay {R : Row r u} {f : Fin u → ℕ} {p : Fin r → ℕ} {t : Star.Triple} {s : ℕ}
    (ev : ∀ i, Even (R.degree f (taps t s) i))
    (paid : ∀ i, R.degree f (taps t s) i = 0 → 0 < p i) :
    2*r+4 + 2*Star.bad t + s ≤ bill (R.degree f (taps t s)) p + toll s := by
  let x := R.port none
  let a := R.degree f (taps t s)
  have e : (Star.count3 t + s)%2 = 0 := Nat.even_iff.mp (row_parity _ _ _ _ ev)
  have z : s ≤ a x := by
    unfold a Box.degree Box.charge
    rw [Fintype.sum_option]
    simp [taps,x,UnitNet.pt]
    omega
  have y : 2*(r-1) ≤ ∑ i ∈ univ.erase x, (a i + 4*p i) := by
    have h (i : Fin r) (_ : i ∈ univ.erase x) : 2 ≤ a i + 4*p i := by
      have q : a i % 2 = 0 := Nat.even_iff.mp (ev i)
      have r : a i = 0 → 0 < p i := paid i
      omega
    simpa [card_erase_of_mem,mul_comm] using sum_le_sum h
  change _ ≤ bill a p + _
  have q : a x % 2 = 0 := Nat.even_iff.mp (ev x)
  rw [bill,← add_sum_erase _ _ (mem_univ x)]
  unfold Star.bad toll
  split_ifs <;> omega

theorem street_length (a b c d e : ℕ)
    (p : (a+b)%2 = 0) (q : (b+c)%2 = 0) (r : (c+d)%2 = 0) (s : (d+e)%2 = 0)
    (ab : 0 < a+b) (ac : 0 < a+c) (ad : 0 < a+d) (ae : 0 < a+e)
    (bc : 0 < b+c) (bd : 0 < b+d) (be : 0 < b+e)
    (cd : 0 < c+d) (ce : 0 < c+e) (de : 0 < d+e) :
    toll a + toll e ≤ 2*(a+b+c+d+e) := by
  unfold toll
  by_cases a0 : a = 0
  · split_ifs <;> omega
  by_cases b0 : b = 0
  · split_ifs <;> omega
  by_cases c0 : c = 0
  · split_ifs <;> omega
  by_cases d0 : d = 0 <;> split_ifs <;> omega

theorem street_pay {f : Fin 3 → ℕ} {v : Bool → ℕ}
    (ev : ∀ i, Even (street.degree f v i)) (ex : street.Exit f v) :
    (∑ b, toll (v b)) ≤ (∑ i, street.degree f v i) + ∑ b, v b := by
  have d0 := Nat.even_iff.mp (ev 0)
  have a01 := Box.cut ex ![true,false,false,false] (u:=0) rfl
  have a02 := Box.cut ex ![true,true,false,false] (u:=0) rfl
  have a03 := Box.cut ex ![true,true,true,false] (u:=0) rfl
  have a04 := Box.cut ex ![true,true,true,true] (u:=0) rfl
  have d1 := Nat.even_iff.mp (ev 1)
  have a12 := Box.cut ex ![false,true,false,false] (u:=1) rfl
  have a13 := Box.cut ex ![false,true,true,false] (u:=1) rfl
  have a14 := Box.cut ex ![false,true,true,true] (u:=1) rfl
  have d2 := Nat.even_iff.mp (ev 2)
  have a23 := Box.cut ex ![false,false,true,false] (u:=2) rfl
  have a24 := Box.cut ex ![false,false,true,true] (u:=2) rfl
  have d3 := Nat.even_iff.mp (ev 3)
  have a34 := Box.cut ex ![false,false,false,true] (u:=3) rfl
  simp [Box.degree,Box.charge,UnitNet.pt,street,Fin.sum_univ_succ]
    at d0 d1 d2 d3 a01 a02 a03 a04 a12 a13 a14 a23 a24 a34
  have h := street_length (v true) (f 0) (f 1) (f 2) (v false)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [street.cost,Fin.sum_univ_three,Fintype.sum_bool,Fintype.sum_bool]
  omega
end Fixture
