module
public import TSP.Parity.Shortcut

@[expose] public section
noncomputable section
namespace UnitNet
open Finset Journey
set_option maxHeartbeats 1200000
variable {X E : Type} {G : Net X E} {f g : E → ℕ}

def Adj (G : Net X E) (x y : X) := ∃ e, (G.a e = x ∧ G.b e = y) ∨ (G.b e = x ∧ G.a e = y)
def Closed (G : Net X E) (f : E → ℕ) (S : Finset X) :=
  ∀ e, 0 < f e → (G.a e ∈ S ↔ G.b e ∈ S)
def Limited (G : Net X E) (f : E → ℕ) (b : ℕ) :=
  ∀ A : Finset (Finset X), (∀ S ∈ A, S.Nonempty ∧ Closed G f S) →
    (A : Set (Finset X)).PairwiseDisjoint id → A.card ≤ b

variable [DecidableEq X]
open scoped Classical in
def two (G : Net X E) (x y : X) : ℕ := if x = y then 0 else if Adj G x y then 1 else 2

theorem bounded (G : Net X E) (x y : X) : two G x y ≤ 2 := by unfold two; split_ifs <;> omega

theorem metric (G : Net X E) : Metric (two G) := by
  classical
  refine ⟨fun x y => ?_,fun x y => ?_,fun x y z => ?_⟩
  · unfold two; split_ifs <;> simp_all
  · have a : Adj G x y ↔ Adj G y x := by apply exists_congr; intro e;tauto
    simp only [two,a,eq_comm (a:=x) (b:=y)]
  by_cases a : x = y
  · subst x;exact Nat.le_add_left _ _
  by_cases b : y = z
  · subst y;exact Nat.le_add_right _ _
  exact (bounded G x z).trans (by unfold two;split_ifs <;> omega)

def pt (x v : X) : ℕ := if x = v then 1 else 0
variable [Fintype E]
def deg (G : Net X E) (f : E → ℕ) (v : X) := ends G f (fun x => pt x v)

theorem deg_add (G : Net X E) (f g : E → ℕ) (v : X) :
    deg G (f+g) v = deg G f v + deg G g v := by simp [deg,ends,add_mul,sum_add_distrib]

theorem deg_le (G : Net X E) (h : f ≤ g) (v : X) : deg G f v ≤ deg G g v :=
  sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (h i))

variable [DecidableEq E]
theorem deg_edge (G : Net X E) (e : E) (v : X) :
    deg G (unit e) v = pt (G.a e) v + pt (G.b e) v := by simp [deg,ends,unit,ite_mul]

omit [Fintype E] [DecidableEq E] in
theorem adj_bound (G : Net X E) {x y : X} (a : Adj G x y) : two G x y ≤ 1 := by
  classical
  unfold two;split_ifs <;> omega

theorem quote {x y : X} {S : Finset X} (w : Walk G x y f S) :
    Covers (two G) x y S (spend G f) ∧ Covers (two G) y x S (spend G f) := by
  induction w with
  | stay x =>
    have e := ((metric G).1 x x).mpr rfl
    exact ⟨⟨[],by simp,by rw [fare,e]; omega⟩,⟨[],by simp,by rw [fare,e]; omega⟩⟩
  | edge e =>
    have t : two G (G.a e) (G.b e) ≤ spend G (unit e) :=
      (adj_bound G ⟨e,.inl ⟨rfl,rfl⟩⟩).trans ((G.pos e).trans_eq (spend_unit G e).symm)
    exact ⟨⟨[],by simp,t⟩,⟨[],by simp,by rw [fare,(metric G).2.1]; exact t⟩⟩
  | rev _ ih => exact ih.symm
  | cat _ _ a b =>
    rw [spend_add]
    exact ⟨covers_cat a.1 b.1,by rw [union_comm,add_comm];exact covers_cat b.2 a.2⟩

end UnitNet
