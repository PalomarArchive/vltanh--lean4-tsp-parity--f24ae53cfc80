module
public import TSP.Parity.Routing

@[expose] public section
noncomputable section
namespace Routing.Layout
open Finset
set_option maxHeartbeats 1600000
variable {X Y C : Type} [Fintype X] [DecidableEq X] [DecidableEq Y]
  {G : Layout X Y C} {g : ℕ} {r : Equiv.Perm X} {A : Finset X}

def Legal (G : Layout X Y C) (r : Equiv.Perm X) :=
  (∀ i, G.kind (r i) = G.kind i) ∧ (∀ i, G.kind i = none → r i = i)

structure Partial (G : Layout X Y C) (g : ℕ) (r : Equiv.Perm X) (A : Finset X) : Prop where
  legal : G.Legal r
  base : ∀ i, G.kind i = none → i ∈ A
  paired : G.Paired A
  safe : ∀ S ⊆ A, S.Nonempty → G.Paired S → EvenRows (G.row ∘ r) S → g < S.card

omit [DecidableEq X] in
theorem start (G : Layout X Y C) (g : ℕ) :
    G.Partial g (Equiv.refl X) (univ.filter fun x => G.kind x = none) := by
  classical
  refine ⟨⟨fun _ => rfl,fun _ _ => rfl⟩,by simp,?_,?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(G.same i).trans (mem_filter.mp hi).2⟩
  rintro S sub ⟨x,hx⟩ _ ev
  have z := ev (G.row x)
  have e : S.filter (fun i => (G.row ∘ Equiv.refl X) i = G.row x) = {x} := by
    ext i
    rw [mem_filter,mem_singleton]
    exact ⟨fun a => G.fixed _ _ (mem_filter.mp (sub a.1)).2 (mem_filter.mp (sub hx)).2 a.2,
      by rintro rfl; exact ⟨hx,rfl⟩⟩
  rw [e,card_singleton,Nat.even_iff] at z
  contradiction

theorem extend (h : G.Partial g r A) {u w : X} (hu : u ∉ A) (hw : w ∉ A)
    (same : G.kind u = G.kind w)
    (far : (G.row ∘ r) w ∉ G.ball (G.row ∘ r) ((G.row ∘ r) u) g) :
    ∃ p, G.Partial g p (insert u (insert (G.mate u) A)) := by
  let p := (Equiv.swap (G.mate u) w).trans r
  have mv : G.mate u ∉ A := fun a => hu (G.inv u ▸ h.paired _ a)
  have uw : u ≠ w := by rintro rfl; exact far (G.center _ _ _)
  have keep (x : X) (hx : x ∈ A) : p x = r x := by
    exact congrArg r (Equiv.swap_apply_of_ne_of_ne (fun e => mv (e ▸ hx)) (fun e => hw (e ▸ hx)))
  refine ⟨p,⟨⟨?_,?_⟩,?_,?_,?_⟩⟩
  · intro i
    rw [show p i = r (Equiv.swap (G.mate u) w i) from rfl,h.legal.1]
    by_cases a : i = G.mate u
    · rw [a,Equiv.swap_apply_left,G.same,same]
    by_cases b : i = w
    · rw [b,Equiv.swap_apply_right,G.same,same]
    rw [Equiv.swap_apply_of_ne_of_ne a b]
  · intro i hi
    rw [keep i (h.base i hi),h.legal.2 i hi]
  · exact fun i hi => mem_insert_of_mem (mem_insert_of_mem (h.base i hi))
  · intro i hi
    simp only [mem_insert] at hi ⊢
    rcases hi with rfl|rfl|hi
    · exact .inr (.inl rfl)
    · exact .inl (G.inv _)
    exact .inr (.inr (h.paired _ hi))
  intro S sub ne paired ev
  by_cases mem : u ∈ S
  · apply G.distant (r:=G.row ∘ r) paired ev mem
    · intro x hx dif
      have a := sub hx
      simp only [mem_insert] at a
      rcases a with rfl|e|ha
      · simp only [p,Equiv.trans_apply,Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm (G.ne _)) uw]
      · exact (dif e).elim
      simp [keep x ha]
    simpa only [p,Function.comp_apply,Equiv.trans_apply,Equiv.swap_apply_left] using far
  have s : S ⊆ A := by
    intro i hi
    have a := sub hi
    simp only [mem_insert] at a
    rcases a with rfl|rfl|a
    · exact (mem hi).elim
    · exact (mem (G.inv u ▸ paired _ hi)).elim
    exact a
  refine h.safe _ s ne paired fun y => ?_
  have e : S.filter (fun i => (G.row ∘ r) i = y) =
      S.filter (fun i => (G.row ∘ p) i = y) := by
    apply filter_congr
    exact fun i hi => by simp [keep i (s hi)]
  rw [e]; exact ev _

variable [Fintype C]
theorem greedy (G : Layout X Y C) (g : ℕ) :
    ∃ r A, G.Partial g r A ∧ (univ \ A).card ≤ 4 * 5^g * Fintype.card C := by
  classical
  let pool := univ.filter fun S : Finset X => ∃ p, G.Partial g p S
  obtain ⟨A,a,maximal⟩ := exists_max_image pool Finset.card
    ⟨_,mem_filter.mpr ⟨mem_univ _,_,G.start g⟩⟩
  obtain ⟨r,h⟩ := (mem_filter.mp a).2
  refine ⟨r,A,h,?_⟩
  let K := univ.image (@some C)
  have sz : K.card = Fintype.card C := by unfold K; rw [card_image_of_injective _ (Option.some_injective C),card_univ]
  rw [← sz]
  apply card_le_mul_card_image_of_maps_to (f:=G.kind) (t:=K) _ (4*5^g)
  · intro y _
    let F := (univ \ A).filter (fun x => G.kind x = y)
    rcases F.eq_empty_or_nonempty with emp|⟨u,hu⟩
    · exact le_trans (le_of_eq (congrArg card emp)) (by simp)
    let D := slots (G.row ∘ r) (G.ball (G.row ∘ r) ((G.row ∘ r) u) g)
    have ub : D.card ≤ 4 * 5^g := le_trans (G.slots_bound _ _) (Nat.mul_le_mul_left 4 (G.ball_bound _ _ _))
    apply le_trans (card_le_card _) ub
    intro w hw
    by_contra outside
    obtain ⟨t,tu⟩ := mem_filter.mp hu
    obtain ⟨v,tv⟩ := mem_filter.mp hw
    have fresh := (mem_sdiff.mp t).2
    obtain ⟨p,z⟩ := extend h fresh (mem_sdiff.mp v).2 (tu.trans tv.symm)
      (fun reach => outside (mem_filter.mpr ⟨mem_univ _,reach⟩))
    have big := maximal _ (mem_filter.mpr ⟨mem_univ _,p,z⟩)
    have l : A ⊂ insert u (insert (G.mate u) A) :=
      ⟨fun _ e => mem_insert_of_mem (mem_insert_of_mem e),fun back => fresh (back (mem_insert_self _ _))⟩
    exact (card_lt_card l).not_ge big
  intro i hi
  cases a : G.kind i with
  | none => exact ((mem_sdiff.mp hi).2 (h.base _ a)).elim
  | some c => exact mem_image.mpr ⟨_,mem_univ c,rfl⟩
end Routing.Layout

namespace Routing.Layout
open Finset
variable {X Y C I : Type} [Fintype X] [DecidableEq X] [DecidableEq Y]
  {G : Layout X Y C} {g : ℕ} {r : Equiv.Perm X} {A : Finset X}

/-- A short member of a disjoint family spends a distinct leftover slot. -/
theorem packing (h : G.Partial g r A) (P : Finset I) (f : I → Finset X)
    (valid : ∀ i ∈ P, (f i).Nonempty ∧ G.Paired (f i) ∧ EvenRows (G.row ∘ r) (f i))
    (dis : (P : Set I).PairwiseDisjoint f) :
    g*P.card ≤ Fintype.card X + g*(univ \ A).card := by
  have small (i : I) (hi : i ∈ P) : g ≤ (f i).card + g*(f i \ A).card := by
    by_cases le : f i ⊆ A
    · obtain ⟨n,p,e⟩ := valid i hi
      exact (h.safe _ le n p e).le.trans (Nat.le_add_right _ _)
    obtain ⟨x,mem,out⟩ := not_subset.mp le
    have pos := card_pos.mpr (show (f i \ A).Nonempty from ⟨x,mem_sdiff.mpr ⟨mem,out⟩⟩)
    exact le_trans (Nat.le_mul_of_pos_right g pos) (Nat.le_add_left _ _)
  have d : (P : Set I).PairwiseDisjoint (fun i => f i \ A) := by
    intro i hi j hj ne
    exact (dis hi hj ne).mono sdiff_subset sdiff_subset
  have u : P.biUnion (fun i => f i \ A) ⊆ univ \ A := by
    intro i hi
    obtain ⟨a,_,t⟩ := mem_biUnion.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp t).2⟩
  have t := sum_le_sum small
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,← mul_sum,← card_biUnion dis,
    ← card_biUnion d] at t
  exact t.trans (Nat.add_le_add (card_le_univ _) (Nat.mul_le_mul_left _ (card_le_card u)))
end Routing.Layout
