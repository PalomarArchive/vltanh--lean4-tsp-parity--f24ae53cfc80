module
public import TSP.Parity.WeightedOrder

@[expose] public section
noncomputable section
namespace Fixture
open Journey Weighted
variable {X : Type} {d : X → X → ℕ} {x y : X} {l : List X}

theorem order_tour : Order x x l ↔ Tour x l := by simp [Order,Tour]
theorem order_path (h : x ≠ y) : Order x y l ↔ Path x y l := by simp [Order,Journey.Path,h]

theorem return_to (hd : Metric d) (x y z : X) (l : List X) :
    fare d x l z ≤ fare d x l y + d y z := by
  induction l generalizing x with
  | nil => exact hd.2.2 x y z
  | cons a l ih =>
    rw [fare,fare,add_assoc]
    exact Nat.add_le_add_left (ih _) _

theorem from_tour (hd : Metric d) (h : Tour x l) (y : X) :
    ∃ r, Order x y r ∧ fare d x r y ≤ fare d x l x + d x y := by
  obtain ⟨r,n,u,v,c,t⟩ := shorten hd x y l
  exact ⟨r,⟨n,u,v,fun a => (h.2.2 a).elim .inl (c a)⟩,(t x).trans (return_to hd _ _ _ _)⟩

theorem close (h : Order x y l) :
    ∃ r, Tour x r ∧ fare d x r x ≤ fare d x l y + d y x := by
  by_cases e : x = y
  · subst y
    exact ⟨l,order_tour.mp h,Nat.le_add_right _ _⟩
  refine ⟨l ++ [y],⟨?_,?_,?_⟩,?_⟩
  · simp [List.nodup_append,h.1]
    rintro _ u rfl; exact h.2.2.1 u
  · simp [h.2.1,e]
  · intro v
    simp only [List.mem_append,List.mem_singleton]
    have := h.2.2.2 v
    tauto
  exact (fare_cat d x y x l []).le
end Fixture
