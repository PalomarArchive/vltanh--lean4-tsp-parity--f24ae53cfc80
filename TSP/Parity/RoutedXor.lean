module
public import TSP.Parity.Routed

@[expose] public section
noncomputable section
namespace Routing
open Star
set_option maxHeartbeats 1200000
variable {n m k d t : ℕ}

def RowsEqual (D : Stems m) (F : Formula m n k) :=
  ∀ i j, ((F (D.other i,j)).1,(F (D.other i,j)).2.1) = ((F (i,j)).1,(F (i,j)).2.1)

def switch (t : ℕ) (i : Fin (2*t)) :=
  dual t (((dual t).symm i).1,!((dual t).symm i).2)

theorem switch_twice (t : ℕ) : Function.Involutive (switch t) := by
  intro i
  simp [switch]

theorem switch_ne (i : Fin (2*t)) : switch t i ≠ i := by
  obtain ⟨⟨j,b⟩,rfl⟩ := (dual t).surjective i
  simp [switch]

def twin (m t : ℕ) (i : Fin (4*(2*t)*m)) : Fin (4*(2*t)*m) :=
  let u := locate m (2*t) i
  (locate m (2*t)).symm (u.1,switch t u.2.1,u.2.2)

def duplicates (m t : ℕ) : Stems (4*(2*t)*m) where
  other := twin m t
  inv := by intro i; simp [twin,switch_twice t _]
  ne := by
    intro i
    apply Ne.intro
    intro h
    have b := congrArg (fun j => (locate m (2*t) j).2.1) h
    simp only [twin,Equiv.apply_symm_apply] at b
    exact switch_ne _ b

theorem copies (A : XOR m n d) (t : ℕ) :
    RowsEqual (duplicates m t) (balanceXOR A (2*t)) := by
  intro i j
  change ((wire A (2*t) (twin m t i,j)).1,(wire A (2*t) (twin m t i,j)).2.1) =
    ((wire A (2*t) (i,j)).1,(wire A (2*t) (i,j)).2.1)
  simp [wire,twin]

def Aligned (F F' : Formula m n k) :=
  ∀ x, ((F x).1,(F x).2.1) = ((F' x).1,(F' x).2.1)

theorem routed (A : XOR m n d) (t g : ℕ) (T : Pairs (2*((2*t)*d))) :
    ∃ F : Formula (4*(2*t)*m) n (2*((2*t)*d)),
      Aligned F (balanceXOR A (2*t)) ∧ Packed (duplicates m t) T F g ∧ RowsEqual (duplicates m t) F ∧
      ∀ a, violations F a = 4*(2*t)*errors A a := by
  obtain ⟨F,sparse,h⟩ := route (duplicates m t) T (balanceXOR A (2*t)) g
  refine ⟨F,h,sparse,?_,?_⟩
  · intro i j
    rw [h,h]
    exact copies A t i j
  intro a
  have e : lit F a = lit (balanceXOR A (2*t)) a := by
    funext x
    simp only [lit,(Prod.mk.inj (h x)).1,(Prod.mk.inj (h x)).2]
  rw [← score_balance,violations,e]; rfl
end Routing
