module
public import TSP.Parity.LocalCut
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Fixture
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000

def checker : Check 8 9 where
  link := ![(0,4),(4,2),(2,5),(5,6),(6,3),(3,7),(7,1),(0,6),(1,5)]
  port := fun u => if u.1 then (if u.2 then 1 else 0) else (if u.2 then 3 else 2)

def through : Bool → Fin 9 → ℕ
  | true => ![1,1,1,1,1,1,1,0,0]
  | false => ![1,1,0,1,0,1,1,1,1]

theorem check_cap : checker.Cap 3 := by
  unfold Box.Cap
  decide +kernel

theorem check_degrees : ∀ b i, checker.degree (through b) (choose b) i = 2 := by
  decide +kernel

theorem check_joined (b : Bool) : checker.Joined (through b) := by
  intro z h x y
  have a (i : Fin 8) : z i = z 0 := by
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    have h7 := h 7
    have h8 := h 8
    cases b <;> simp [checker,through] at * <;> fin_cases i <;> grind
  exact (a x).trans (a y).symm

theorem check_pure {f : Fin 9 → ℕ} {p : Bool × Bool → ℕ}
    (tight : ∀ v, checker.degree f p v = 2) (exit : checker.Exit f p) : pure p := by
  have t0 := Box.cut exit ![true,false,false,false,true,false,false,false] (u:=0) rfl
  have t1 := Box.cut exit ![false,false,true,false,true,false,false,false] (u:=4) rfl
  have t2 := Box.cut exit ![false,false,false,false,false,true,true,false] (u:=5) rfl
  have t3 := Box.cut exit ![false,false,false,true,false,false,false,true] (u:=3) rfl
  have t4 := Box.cut exit ![false,true,false,false,false,false,false,true] (u:=7) rfl
  have t5 := Box.cut exit ![true,false,true,false,true,true,true,false] (u:=0) rfl
  have t6 := Box.cut exit ![false,true,false,true,false,true,true,true] (u:=6) rfl
  have t7 := Box.cut exit ![true,true,true,true,true,true,true,true] (u:=0) rfl
  simp only [tight] at t0 t1 t2 t3 t4 t5 t6 t7
  simp [checker,Fin.sum_univ_succ] at t0 t1 t2 t3 t4 t5 t6 t7
  have d0 := tight 0
  have d1 := tight 1
  have d2 := tight 2
  have d3 := tight 3
  have d4 := tight 4
  have d5 := tight 5
  have d6 := tight 6
  have d7 := tight 7
  simp [Box.degree,Box.charge,checker,UnitNet.pt,Fintype.sum_prod_type,Fin.sum_univ_succ] at d0 d1 d2 d3 d4 d5 d6 d7
  have h := TSP.Gadgets.checker_cover (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases h with h|h
  · refine ⟨true,?_⟩
    funext ⟨i,j⟩;cases i <;> cases j <;> simp [choose] <;> omega
  refine ⟨false,?_⟩
  funext ⟨i,j⟩;cases i <;> cases j <;> simp [choose] <;> omega
end Fixture
