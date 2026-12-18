module
public import TSP.Parity.Base

@[expose] public section
noncomputable section
namespace Routing
open Finset
set_option maxHeartbeats 1700000

/-- A slot is paired to the other end of its path. Slots of kind none
are the fixed endpoints of stems between duplicate rows. -/
structure Layout (X Y C : Type) [Fintype X] [DecidableEq Y] where
  row : X → Y
  kind : X → Option C
  mate : X → X
  inv : Function.Involutive mate
  ne : ∀ i, mate i ≠ i
  same : ∀ i, kind (mate i) = kind i
  capacity : ∀ y, #{i | row i = y} ≤ 4
  fixed : ∀ i j, kind i = none → kind j = none → row i = row j → i = j

namespace Layout
variable {X Y C : Type} [Fintype X] [DecidableEq X] [DecidableEq Y] (G : Layout X Y C)

def Paired (S : Finset X) := ∀ x ∈ S, G.mate x ∈ S

omit [DecidableEq X] in
theorem flip {x y : X} : G.mate x = y ↔ x = G.mate y :=
  ⟨fun e => (G.inv x).symm.trans (congrArg G.mate e),
    fun e => (congrArg G.mate e).trans (G.inv y)⟩

theorem paired_even {S : Finset X} (h : G.Paired S) : Even S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have y := h _ hx
    have t := mem_erase.mpr ⟨G.ne x,y⟩
    have b := ih ((S.erase x).erase (G.mate x))
      ((erase_subset _ _).trans_ssubset (erase_ssubset hx)) (by
        intro z hz
        obtain ⟨n,u⟩ := mem_erase.mp hz
        obtain ⟨p,v⟩ := mem_erase.mp u
        exact mem_erase.mpr ⟨fun e => p (G.inv.injective e),
          mem_erase.mpr ⟨fun e => n (G.flip.mp e),h _ v⟩⟩)
    rw [← card_erase_add_one hx,← card_erase_add_one t]
    rw [add_assoc]
    exact b.add (even_two)

def slots (f : X → Y) (rows : Finset Y) : Finset X := univ.filter (fun x => f x ∈ rows)

def ball (f : X → Y) (y : Y) : ℕ → Finset Y
  | 0 => {y}
  | n+1 => ball f y n ∪ (slots f (ball f y n)).image (f ∘ G.mate)

omit [DecidableEq X] in
theorem mono (f : X → Y) (y : Y) : Monotone (G.ball f y) :=
  monotone_nat_of_le_succ fun n => by rw [ball]; exact subset_union_left

omit [DecidableEq X] in
theorem center (f : X → Y) (y : Y) (n : ℕ) : y ∈ G.ball f y n :=
  G.mono f y (Nat.zero_le n) (by simp [ball])

theorem slots_bound (r : Equiv.Perm X) (rows : Finset Y) :
    (slots (G.row ∘ r) rows).card ≤ 4 * rows.card := by
  rw [← card_image_of_injective _ r.injective]
  apply card_le_mul_card_image_of_maps_to (f:=G.row) (t:=rows) _ 4
  · intro b _
    exact le_trans (card_le_card (filter_subset_filter _ (subset_univ _))) (G.capacity b)
  intro i hi
  obtain ⟨x,a,rfl⟩ := mem_image.mp hi
  exact (mem_filter.mp a).2

theorem ball_bound (r : Equiv.Perm X) (y : Y) (g : ℕ) :
    (G.ball (G.row ∘ r) y g).card ≤ 5^g := by
  induction g with
  | zero => simp [ball]
  | succ i ih =>
    rw [ball,pow_succ]
    apply le_trans (card_union_le _ _)
    apply le_trans (Nat.add_le_add_left (le_trans card_image_le (G.slots_bound r _)) _)
    omega

def EvenRows (f : X → Y) (S : Finset X) := ∀ y, Even (S.filter fun x => f x = y).card

omit [Fintype X] [DecidableEq X] in
theorem even_part {f : X → Y} {S : Finset X} (h : EvenRows f S) (U : Finset Y) :
    Even (S.filter fun x => f x ∈ U).card := by
  rw [card_eq_sum_card_fiberwise (f:=f) (s:=S.filter fun x => f x ∈ U) (t:=U) (fun _ hx => (mem_filter.mp hx).2)]
  apply even_sum
  intro y hy
  have eq : (S.filter fun x => f x ∈ U).filter (fun x => f x = y) =
      S.filter (fun x => f x = y) := by ext x; simp; grind
  rw [eq]
  exact h y

/-- A short even set through a new edge reaches the far endpoint
using the remaining edges. Until it does, an even cut forces growth. -/
theorem distant {S : Finset X} {u : X} {f r : X → Y} {g : ℕ}
    (paired : G.Paired S) (even : EvenRows f S) (hu : u ∈ S)
    (same : ∀ x ∈ S, x ≠ G.mate u → f x = r x)
    (far : f (G.mate u) ∉ G.ball r (r u) g) : g < S.card := by
  let A (n : ℕ) := S.filter (fun x => f x ∈ G.ball r (r u) n)
  have mem (n : ℕ) : u ∈ A n :=
    mem_filter.mpr ⟨hu, by rw [same u hu (Ne.symm (G.ne u))]; exact G.center _ _ _⟩
  have grow (n : ℕ) (hn : n < g) : A n ⊂ A (n+1) := by
    refine ⟨?_,?_⟩
    · intro x hx
      have p := mem_filter.mp hx
      exact mem_filter.mpr ⟨p.1,G.mono _ _ (Nat.le_succ n) p.2⟩
    intro close
    have ev : G.Paired ((A n).erase u) := by
      intro x hx
      obtain ⟨ne,hx⟩ := mem_erase.mp hx
      obtain ⟨hs,inside⟩ := mem_filter.mp hx
      have w : x ≠ G.mate u := by
        rintro rfl
        exact far (G.mono _ _ hn.le inside)
      have t : G.mate x ≠ G.mate u := fun e => ne (G.inv.injective e)
      refine mem_erase.mpr ⟨mt G.flip.mp w,close (mem_filter.mpr ⟨paired x hs,?_⟩)⟩
      rw [same _ (paired x hs) t,ball]
      rw [same x hs w] at inside
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,inside⟩,rfl⟩)
    have b := G.paired_even ev
    have a : Even (A n).card := even_part even _
    have := card_erase_add_one (mem n)
    rw [Nat.even_iff] at a b
    omega
  have h (n : ℕ) (hn : n ≤ g) : n < (A n).card := by
    induction n with
    | zero => exact card_pos.mpr ⟨u,mem _⟩
    | succ n ih =>
      have := card_lt_card (grow n hn)
      exact lt_of_le_of_lt (ih (by omega)) this
  exact lt_of_lt_of_le (h g le_rfl) (card_le_card (filter_subset _ _))
end Layout
end Routing
