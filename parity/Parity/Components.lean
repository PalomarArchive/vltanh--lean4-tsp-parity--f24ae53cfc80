module
public import Parity.Islands

@[expose] public section
noncomputable section
namespace Star
set_option synthInstance.maxSize 1024
open Finset
set_option maxHeartbeats 2500000
variable {k B : ℕ}

abbrev V (k : ℕ) := Bool × Fin k × Option I
abbrev Region (k : ℕ) := Finset (V k)
def c (b : Bool) (i : Fin k) : V k := (b,i,none)
def leaf (b : Bool) (e : Stub k) : V k := (b,e.1,some e.2.1)
def first (a : Label k) (v : V k) :=
  match v.2.2 with
  | none => (a v.1).port v.2.1
  | some j => (a v.1).spoke v.2.1 j
def rest (a : Label k) (v : V k) :=
  match v.2.2 with
  | none => (a v.1).spoke v.2.1
  | some j => (a v.1).stub v.2.1 j
def mark (x y : Bool) := decide (x = y)
def rail (T : Template k) (a : Label k) (b : Bool) (e : Stub k) :=
  mark (readBit (T.signs b).stub e) (readBit (a b).stub e)

/-- A set of checker pairs closed under all single rails and disjoint
    from the hub. Every selected port reaches the hub via a forced arm
    and stem. The two checker nodes of a pair have already been joined. -/
def Closed (T : Template k) (a : Label k) (R : Region k) : Prop :=
  R.Nonempty ∧
  (∀ b i, (T.signs b).port i = (a b).port i → c b i ∉ R) ∧
  (∀ b i j, (T.signs b).spoke i j = (a b).spoke i j →
    (c b i ∈ R ↔ (b,i,some j) ∈ R)) ∧
  (∀ e, rail T a true e = true → (leaf true e ∈ R ↔ leaf false (T.π e) ∈ R))

def Packs (T : Template k) (a : Label k) (P : Finset (Region k)) :=
  (∀ R ∈ P, Closed T a R) ∧ (P : Set (Region k)).PairwiseDisjoint id

open scoped Classical in
def packs (T : Template k) (a : Label k) :=
  univ.filter fun P : Finset (Region k) => Packs T a P

/-- Maximum number of disjoint nonempty closed sets, equivalently the
    number of single-rail components that miss the hub. -/
def components (T : Template k) (a : Label k) : ℕ := (packs T a).sup Finset.card

def inside (T : Template k) (a : Label k) (R : Region k) (b : Bool) : Bank k :=
  fun i j r => decide ((b,i,some j) ∈ R) && rail T a b (i,j,r)
def part (T : Template k) (a : Label k) (R : Region k) :=
  (inside T a R true,inside T a R false)

theorem parts_match {T : Template k} {a : Label k} {R : Region k}
    (co : Coherent T.π a) (h : Closed T a R) :
    agrees T.π (inside T a R true) (inside T a R false) := by
  intro e
  change (decide (leaf true e ∈ R) && rail T a true e) =
    (decide (leaf false (T.π e) ∈ R) && rail T a false (T.π e))
  have t : rail T a false (T.π e) = rail T a true e := by
    rw [rail,rail, T.common e, co e]
  rw [t]
  cases w : rail T a true e
  · simp
  · simp [h.2.2.2 e w]

theorem highlighted (a : Side k) (ba : Balanced a) (v : Bool) :
    Balanced (if v then a else flip a) := by
  cases v
  · have h : ∀ (p : Bool) (t : Triple), p.toNat + count3 t = 2 →
        (!p).toNat + count3 (fun j => !(t j)) = 2 := by decide +kernel
    exact ⟨fun i => h _ _ (ba.1 i),fun i j => h _ _ (ba.2.1 i j),
      by simp only [Bool.false_eq_true,↓reduceIte];have := (flip_counts a).2.1;have := ba.2.2;omega⟩
  exact ba

/-- A selected leaf contributes one socket if the spoke is used and two
    otherwise. Any selected center inside a closed set has two used spokes. -/
theorem profile {T : Template k} {R : Region k} {v : Bool} (h : Closed T (paintAll v) R)
    (b : Bool) (i : Fin k) :
    ones (inside T (paintAll v) R b i) ≠ 1 ∧
    (ones (inside T (paintAll v) R b i) = 0 →
      c b i ∉ R ∧ ∀ j, (b,i,some j) ∉ R) := by
  let s := if v then T.signs b else flip (T.signs b)
  have bs : Balanced s := highlighted _ (T.balanced _) _
  have eq (z : Bool) : (if v then z else !z) = mark z v := by
    cases v <;> cases z <;> rfl
  have pp : s.port i = true → c b i ∉ R := by
    apply fun d => h.2.1 b i ?_
    change (T.signs b).port i = v
    cases v <;> simp_all [s, flip]
  have sp (j : I) : s.spoke i j = true → (c b i ∈ R ↔ (b,i,some j) ∈ R) := by
    apply fun d => h.2.2.1 b i j ?_
    change (T.signs b).spoke i j = v
    cases v <;> simp_all [s, flip]
  let x (j : I) := decide ((b,i,some j) ∈ R)
  have cnt (j : I) : count3 (inside T (paintAll v) R b i j) =
      if x j then count3 (s.stub i j) else 0 := by
    have e : inside T (paintAll v) R b i j = fun r => x j && s.stub i j r := by
      funext r
      change (x j && mark ((T.signs b).stub i j r) v) = _
      rw [← eq]
      cases v <;> rfl
    rw [e]
    cases x j <;> simp [count3]
  have loc : ∀ (p : Bool) (t x : Triple) (y : Bool),
      p.toNat + count3 t = 2 → (p = true → y = false) →
      (∀ j, t j = true → (y = true ↔ x j = true)) →
      let z := ∑ j, if x j then 2 - (t j).toNat else 0
      z ≠ 1 ∧ (z = 0 → y = false ∧ ∀ j, x j = false) := by simp only []; decide +kernel
  have aux := loc (s.port i) (s.spoke i) x (decide (c b i ∈ R)) (bs.1 i)
    (fun d => decide_eq_false (pp d)) (fun j e => by simpa [x] using sp j e)
  have u (j : I) : count3 (s.stub i j) = 2 - (s.spoke i j).toNat := by
    have := bs.2.1 i j; omega
  unfold ones
  simp only [cnt, u]
  simpa [x] using aux

theorem region_island {T : Template k} {v : Bool} {R : Region k}
    (h : Closed T (paintAll v) R) : Island T.π (part T (paintAll v) R) := by
  have ok : Coherent T.π (paintAll v) := fun _ => rfl
  have m := parts_match ok h
  refine ⟨m,?_,fun i => (profile h true i).1, fun i => (profile h false i).1⟩
  change 0 < weight (inside T (paintAll v) R true)
  by_contra! e
  have z (b : Bool) : weight (inside T (paintAll v) R b) = 0 := by
    have := agrees_weight m
    cases b <;> omega
  obtain ⟨⟨b,i,j⟩,mem⟩ := h.1
  have zero := (sum_eq_zero_iff_of_nonneg (f := fun i => ones (inside T (paintAll v) R b i))
    (s := univ) (by intros;omega)).mp (z b) i (mem_univ _)
  have w := (profile h b i).2 zero
  cases j with
  | none => exact w.1 mem
  | some j => exact w.2 j mem

theorem packing_bound {T : Template k} (thin : Thin T.π B) (v : Bool) :
    B * components T (paintAll v) ≤ k := by
  classical
  let f := part T (paintAll v)
  have each (P : Finset (Region k)) (hp : P ∈ packs T (paintAll v)) : B * P.card ≤ k := by
    obtain ⟨closed,dis⟩ := (mem_filter.mp hp).2
    have dd : (P : Set (Region k)).PairwiseDisjoint (fun R => support (f R).1) := by
      intro R hR S hS ne
      apply disjoint_left.mpr
      intro e a b
      have ar : leaf true e ∈ R := of_decide_eq_true (Bool.and_eq_true_iff.mp (mem_filter.mp a).2).1
      have as' : leaf true e ∈ S := of_decide_eq_true (Bool.and_eq_true_iff.mp (mem_filter.mp b).2).1
      exact disjoint_left.mp (dis hR hS ne) ar as'
    have inj : Set.InjOn f ↑P := by
      intro R hR S hS eq
      by_contra ne
      have d : Disjoint (support (f R).1) (support (f S).1) := dd hR hS ne
      rw [← eq,disjoint_self] at d
      have u : 0 < (support (f R).1).card := by
        rw [card_support]; exact (region_island (closed _ hR)).2.1
      simp [d] at u
    rw [← card_image_of_injOn inj]
    apply thin
    · intro a ha
      obtain ⟨R,hR,rfl⟩ := mem_image.mp ha
      exact region_island (closed _ hR)
    · intro a ha b hb ne
      obtain ⟨R,hR,rfl⟩ := mem_image.mp ha
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hb
      exact dd hR hS (fun e => ne (congrArg f e))
  have ne : (packs T (paintAll v)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Packs,Set.PairwiseDisjoint,Set.Pairwise]⟩⟩
  obtain ⟨P,hP,eq⟩ := exists_mem_eq_sup _ ne (Finset.card)
  rw [components, eq]
  exact each P hP

end Star
