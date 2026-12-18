module
public import TSP.Parity.Strip

@[expose] public section
noncomputable section
namespace Fixture
open Finset Journey UnitNet
set_option maxHeartbeats 1700000
variable {X E : Type} [DecidableEq X] [Fintype X] [Fintype E]
  {G : Net X E} {f : E → ℕ} {b : ℕ}

theorem connect (root : X) (one : ∀ i, G.w i = 1)
    (full : Joined G (fun _ => 1)) (small : Limited G f b) (ev : ∀ v, Even (deg G f v)) :
    ∃ g, Euler G g ∧ spend G g ≤ spend G f + 2*b := by
  classical
  let H : Board.Shape X E Unit := ⟨G.a,G.b,fun _ => root,fun _ _ => 0⟩
  let s : E ⊕ Unit → Bool
    | .inl i => decide (0 < f i)
    | .inr _ => true
  have exit : Board.Exits H := by
    rintro R ⟨x,hx⟩
    by_contra! h
    have z : Stable G (fun _ => 1) (fun y => decide (y ∈ R)) := by
      intro i _
      have a : G.a i ∈ R ↔ G.b i ∈ R := h (.inl i)
      simp [a]
    have u := full _ z x root
    exact h (.inr ()) (of_decide_eq_true (u.symm.trans (decide_eq_true hx)))
  have thin : Board.Sparse H s 1 b := by
    intro A h d
    rw [one_mul]
    apply small A _ d
    intro U hu
    exact ⟨(h U hu).1,fun i a => (h U hu).2 (.inl i) (decide_eq_true a)⟩
  obtain ⟨D,serve,c⟩ := Board.service exit thin
  let r (i : E) : ℕ := if Sum.inl i ∈ D then 1 else 0
  have count : (∑ i, r i) ≤ b := by
    simp only [r,sum_boole,Nat.cast_id]
    rw [one_mul] at c
    apply le_trans _ c
    rw [← card_image_of_injective _ (@Sum.inl_injective E Unit)]
    exact card_le_card (by rintro _ h;obtain ⟨i,t,rfl⟩ := mem_image.mp h;exact (mem_filter.mp t).2)
  let g (i : E) := f i + 2*r i
  have live (z) (h : Stable G g z) (x) : z x = z root := by
    by_contra ne
    let R := univ.filter fun y => z y ≠ z root
    have inside (i) (p : 0 < g i) : Board.internal H (.inl i) R := by
      change G.a i ∈ R ↔ G.b i ∈ R
      simp [R,h i p]
    have cl : Board.Closed H s R := by
      refine ⟨⟨x,mem_filter.mpr ⟨mem_univ _,ne⟩⟩,?_⟩
      rintro (i|y) a
      · exact inside i ((of_decide_eq_true a).trans_le (Nat.le_add_right _ _))
      change root ∉ R
      simp [R]
    obtain ⟨i|u,p,hp⟩ := serve R cl
    · exact hp (inside i (by simp [g,r,p]))
    exact hp (cl.2 _ rfl)
  refine ⟨g,⟨fun z => ?_,fun z h x y => (live z h x).trans (live z h y).symm⟩,?_⟩
  · have e : ends G g z = ends G f z + 2*ends G r z := by
      simp [ends,g,add_mul,sum_add_distrib,← mul_sum,mul_assoc]
    rw [e,Nat.add_mul_mod_self_left,even_degrees ev]
  simp [spend,g,one,sum_add_distrib,← mul_sum,count]
end Fixture
