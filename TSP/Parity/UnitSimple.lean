module
public import TSP.Parity.UnitRead

@[expose] public section
noncomputable section
namespace UnitNet
open Finset Journey
set_option maxHeartbeats 1400000
variable {X E : Type} [DecidableEq X] [DecidableEq E] [Fintype X] [Fintype E]
  {G : Net X E} {f : E → ℕ} {d : X → ℕ}

theorem simple (h : Tight G f d) (sz : 3 ≤ Fintype.card X) (e : E) : f e ≤ 1 := by
  by_contra! lt
  let D : Finset X := {G.a e,G.b e}
  have exists_out : ∃ v, v ∉ D := by
    by_contra! full
    have c : D.card ≤ 2 := (card_insert_le _ _).trans (by simp)
    rw [eq_univ_of_forall full,card_univ] at c
    omega
  obtain ⟨o,no⟩ := exists_out
  have same (x : X) (mem : x ∈ D) :
      d x = 0 ∧ ∀ i, 0 < f i → (G.a i = x ∨ G.b i = x) → i = e := by
    let u : E → ℕ := fun i => f i * (pt (G.a i) x + pt (G.b i) x)
    have b : ∑ i, u i + d x = 2 := h.1 x
    have a : 2 ≤ u e := by
      simp only [D,mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl <;> simp [u,pt,mul_add] <;> omega
    have le := single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ e)
    refine ⟨by omega,fun i p q => ?_⟩
    by_contra ne
    have pos : 0 < u i := by
      rcases q with rfl|rfl <;> simp [u,pt,p]
    have more : (∑ j ∈ ({i,e} : Finset E), u j) ≤ ∑ j, u j :=
      sum_le_sum_of_subset (subset_univ _)
    rw [sum_pair ne] at more
    omega
  let z (i) := decide (i ∈ D)
  have fix : Fixed G f d z := by
    constructor
    · intro i p
      by_cases a : G.a i ∈ D
      · rw [(same _ a).2 i p (.inl rfl)]
        simp [z,D]
      by_cases b : G.b i ∈ D
      · rw [(same _ b).2 i p (.inr rfl)]
        simp [z,D]
      simp [z,a,b]
    intro v hd
    exact decide_eq_false fun u => hd.ne' (same v u).1
  have v := h.2 z fix (G.a e) o
  rw [show z o = false from decide_eq_false no] at v
  simp [z,D] at v

omit [DecidableEq E] [Fintype X] in
theorem neighbors (G : Net X E) (v : X) :
    ∃ A : Finset X, A.card ≤ deg G (fun _ => 1) v ∧ ∀ y, Adj G v y → y ∈ A := by
  let A := univ.filter fun i => G.a i = v
  let B := univ.filter fun i => G.b i = v
  refine ⟨A.image G.b ∪ B.image G.a,?_,?_⟩
  · apply le_trans (card_union_le _ _)
    apply le_trans (Nat.add_le_add card_image_le card_image_le)
    simp [A,B,deg,ends,pt,sum_add_distrib]
  rintro y ⟨e,⟨a,rfl⟩|⟨a,rfl⟩⟩
  · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,a⟩))
  exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,a⟩))
end UnitNet
