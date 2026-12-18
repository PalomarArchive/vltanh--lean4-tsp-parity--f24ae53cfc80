module
public import TSP.Parity.Spec

@[expose] public section
noncomputable section
open Finset
namespace TSP.Parity
variable {p n : ℕ} (e : Fin p → Fin p → ℕ) (f : Fin p → Fin n → ℕ)

/-- Direct edges have selected multiplicities `t`. Each component without
ports takes one bit, and `S` consists of the components taking one. -/
def Minority : Prop :=
  ∀ (t : Fin p → Fin p → ℕ) (S : Finset (Fin n)) (l : Fin p → ℕ),
    (∀ x y, t x y = t y x) → (∀ x y, t x y ≤ e x y) → (∀ x, l x ≤ 1) →
    let w := fun x => l x + ((∑ y, t x y) + ∑ i ∈ S, f x i)
    (∀ x, Even (w x)) →
    min (∑ x, l x) (p - ∑ x, l x) ≤ #{x | w x = 2}

def touch (x : Fin p) := univ.filter fun i => 0 < f x i
def boundary (x y : Fin p) := e x y + ∑ i ∈ touch f x, f y i
def ends (a : Fin p × Fin p) : Finset (Fin p) := {a.1, a.2}

/-- A collision uses a center, a different port hit twice and the
components incident to the center. A packing has disjoint supports. -/
def Packing (Q : Finset (Fin p × Fin p)) : Prop :=
  (∀ a ∈ Q, a.1 ≠ a.2 ∧ 2 ≤ boundary e f a.1 a.2) ∧
  (Q : Set _).Pairwise fun a b =>
    Disjoint (ends a) (ends b) ∧ Disjoint (touch f a.1) (touch f b.1)

private def cap (i : Fin n) := ∑ y, f y i

private theorem support_le {α : Type} [Fintype α] (g : α → ℕ) :
    #{i | 0 < g i} ≤ ∑ i, g i := by
  rw [card_filter]
  exact sum_le_sum fun i _ => by split <;> omega

private theorem slots (row : ∀ x, (∑ y, e x y) + ∑ i, f x i = 3) (x : Fin p) :
    (∑ y, e x y) + #(touch f x) ≤ 3 := by
  exact (Nat.add_le_add_left (support_le (f x)) _).trans (row x).le

private theorem spill (hp : 8 ≤ p) (row : ∀ x, (∑ y, e x y) + ∑ i, f x i = 3)
    (x : Fin p) (small : ∀ i ∈ touch f x, 8 * cap f i ≤ p) :
    2 * (1 + ∑ y, boundary e f x y) ≤ p := by
  have h : 8 * (∑ i ∈ touch f x, cap f i) ≤ #(touch f x) * p := by
    rw [mul_sum, ← sum_const_nat (s := touch f x) (f := fun _ => p) (by intros; rfl)]
    exact sum_le_sum small
  have h' : 8 * (∑ y, e x y) ≤ p * (∑ y, e x y) := Nat.mul_le_mul_right _ hp
  have h'' := Nat.mul_le_mul_left p (slots e f row x)
  rw [mul_add, mul_comm p #(touch f x)] at h''
  unfold boundary
  rw [sum_add_distrib, sum_comm (s := univ) (t := touch f x)]
  unfold cap at h
  omega

private theorem collision (hp : 8 ≤ p) (sym : ∀ x y, e x y = e y x)
    (row : ∀ x, (∑ y, e x y) + ∑ i, f x i = 3)
    (good : Minority e f) (x : Fin p) (small : ∀ i ∈ touch f x, 8 * cap f i ≤ p) :
    ∃ y, x ≠ y ∧ 2 ≤ boundary e f x y := by
  by_contra! h
  let t := fun y z => if y = x ∨ z = x then e y z else 0
  let l := fun y => if y = x then 1 else boundary e f x y
  let w := fun y => l y + ((∑ z, t y z) + ∑ i ∈ touch f x, f y i)
  have ts : ∀ y z, t y z = t z y := by
    intro y z
    simp only [t, sym y z, or_comm (a := z = x)]
  have tl : ∀ y z, t y z ≤ e y z := by
    intro y z
    unfold t
    split <;> omega
  have ll : ∀ y, l y ≤ 1 := by
    intro y
    unfold l
    split
    · exact le_rfl
    · next hy => exact Nat.le_of_lt_succ (h y (Ne.symm hy))
  have center : w x = 4 := by
    have hx : ∑ i ∈ touch f x, f x i = ∑ i, f x i := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      simp [touch] at hi
      exact hi
    simp [w, l, t, hx, row x]
  have other (y) (hy : y ≠ x) : w y = l y + l y := by
    have he : (∑ z, t y z) = e x y := by
      simp [t, hy, sym x y]
    simp [w, he, l, hy, boundary]
  have ev : ∀ y, Even (w y) := by
    intro y
    by_cases hy : y = x
    · subst y
      rw [center]
      exact ⟨2, rfl⟩
    · exact ⟨_, other y hy⟩
  have count := good t (touch f x) l ts tl ll ev
  change min (∑ y, l y) (p - ∑ y, l y) ≤ #{y | w y = 2} at count
  have low : (∑ y, l y) ≤ 1 + ∑ y, boundary e f x y := by
    calc
      _ ≤ ∑ y, ((if y = x then 1 else 0) + boundary e f x y) := by
        refine sum_le_sum fun y _ => ?_
        unfold l
        split <;> omega
      _ = _ := by simp [sum_add_distrib]
  have high : 1 + #{y | w y = 2} ≤ ∑ y, l y := by
    rw [card_filter]
    nth_rw 1 [show 1 = ∑ y : Fin p, if y = x then 1 else 0 by simp]
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases hy : y = x
    · subst y
      simp [center, l]
    · rw [other y hy, ite_eq_right hy]
      split <;> omega
  have := spill e f hp row x small
  omega

private theorem cover (b : ℕ) (pack : ∀ Q, Packing e f Q → #Q ≤ b) :
    ∃ H : Finset (Fin p), #H ≤ 2 * b ∧
      ∀ x y, x ≠ y → 2 ≤ boundary e f x y → x ∉ H → y ∉ H →
      ¬ Disjoint (touch f x) (H.biUnion (touch f)) := by
  classical
  let A := univ.filter (Packing e f)
  have amem (Q) : Q ∈ A ↔ Packing e f Q := by simp [A]
  have hn : A.Nonempty := ⟨∅, (amem _).mpr (by simp [Packing])⟩
  obtain ⟨Q, hQ, largest⟩ := exists_max_image A card hn
  have hq := (amem Q).mp hQ
  let H := Q.biUnion ends
  have hends {a} (ha : a ∈ Q) : ends a ⊆ H := fun _ hu => mem_biUnion.mpr ⟨_, ha, hu⟩
  refine ⟨H, ?_, ?_⟩
  · calc
      #H ≤ ∑ a ∈ Q, #(ends a) := card_biUnion_le
      _ ≤ ∑ _a ∈ Q, 2 := by
        apply sum_le_sum
        intro a _
        exact (card_insert_le _ _).trans (by simp)
      _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_left 2 (pack Q hq)
  · intro x y hxy hit hx hy hd
    have fresh : (x, y) ∉ Q := fun h => hx (hends h (by simp [ends]))
    have bigger : Packing e f (insert (x, y) Q) := by
      refine ⟨?_, ?_⟩
      · rw [forall_mem_insert]
        exact ⟨⟨hxy, hit⟩, hq.1⟩
      rw [coe_insert, Set.pairwise_insert]
      refine ⟨hq.2, ?_⟩
      intro a ha _
      have dis : Disjoint (ends (x, y)) (ends a) := by
        refine disjoint_left.mpr fun z hz hz' => ?_
        simp [ends] at hz
        rcases hz with rfl | rfl
        · exact hx (hends ha hz')
        · exact hy (hends ha hz')
      have d : Disjoint (touch f x) (touch f a.1) := by
        apply hd.mono_right
        exact fun _ hi => mem_biUnion.mpr ⟨_, hends ha (by simp [ends]), hi⟩
      exact ⟨⟨dis, d⟩, dis.symm, d.symm⟩
    have h := largest _ ((amem _).mpr bigger)
    rw [card_insert_of_notMem fresh] at h
    omega

private theorem heavy_bound (hp : 8 ≤ p)
    (row : ∀ x, (∑ y, e x y) + ∑ i, f x i = 3) :
    #{i | p < 8 * cap f i} ≤ 24 := by
  let L := univ.filter fun i => p < 8 * cap f i
  have all : (∑ i, cap f i) ≤ p * 3 := by
    unfold cap
    rw [sum_comm]
    exact (sum_le_sum (s := univ) (g := fun _ => 3) fun x _ =>
      (Nat.le_add_left _ _).trans (row x).le).trans (by simp)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p by omega)
  calc
    _ = ∑ _i ∈ L, p := by simp [L]
    _ ≤ ∑ i ∈ L, 8 * cap f i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
    _ ≤ 8 * ∑ i, cap f i := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ L))
    _ ≤ _ := by omega

private theorem neighbors {α : Type} [Fintype α] [DecidableEq α]
    (g : Fin p → α → ℕ) (H : Finset (Fin p)) (deg : ∀ x, (∑ i, g x i) ≤ 3) :
    #(H.biUnion (fun x => univ.filter fun i => 0 < g x i)) ≤ 3 * #H := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _x ∈ H, 3 := sum_le_sum fun x _ => (support_le (g x)).trans (deg x)
    _ = _ := by simp [mul_comm]


/-- Theorem `thm:density`. Count the direct neighbors of a maximal
collision packing and the incidences of its components and large components. -/
theorem density (s : Fin n → ℕ) (b : ℕ) (hp : 8 ≤ p)
    (sym : ∀ x y, e x y = e y x)
    (row : ∀ x, (∑ y, e x y) + ∑ i, f x i = 3)
    (capacity : ∀ i, (∑ x, f x i) ≤ 2 * s i + 2)
    (good : Minority e f) (pack : ∀ Q, Packing e f Q → #Q ≤ b) :
    3 * p ≤ 2 * (p + ∑ i, s i) + 48 + 20 * b := by
  obtain ⟨H, hH, hits⟩ := cover e f b pack
  let D := H.biUnion (fun x => univ.filter fun y => 0 < e x y)
  let L := univ.filter fun i => p < 8 * cap f i
  let K := L ∪ H.biUnion (touch f)
  have hd : #D ≤ 3 * #H := neighbors e H fun x => (Nat.le_add_right _ _).trans (row x).le
  have he : #(H ∪ D) ≤ #H + 3 * #H := (card_union_le _ _).trans (Nat.add_le_add_left hd _)
  have hk : #K ≤ 24 + 3 * #H := (card_union_le _ _).trans
    (Nat.add_le_add (heavy_bound e f hp row)
      (neighbors f H fun x => (Nat.le_add_left _ _).trans (row x).le))
  have reach (x) (hx : x ∉ H ∪ D) : 1 ≤ ∑ i ∈ K, f x i := by
    by_contra! zero
    have away : Disjoint (touch f x) K := by
      refine disjoint_left.mpr fun i hi hi' => ?_
      exact (not_lt_of_ge (single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) hi'))
        (lt_of_lt_of_le zero (mem_filter.mp hi).2)
    have small : ∀ i ∈ touch f x, 8 * cap f i ≤ p := by
      intro i hi
      exact le_of_not_gt fun h => disjoint_left.mp away hi
        (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    obtain ⟨y, hne, hit⟩ := collision e f hp sym row good x small
    have hy : y ∉ H := by
      intro hy
      have no : e x y = 0 := by
        rw [sym]
        exact Nat.eq_zero_of_not_pos fun h => hx (mem_union_right _
          (mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
      have none : ∑ i ∈ touch f x, f y i = 0 := by
        refine sum_eq_zero fun i hi => Nat.eq_zero_of_not_pos fun h => ?_
        exact disjoint_left.mp away hi (mem_union_right _
          (mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
      simp [boundary, no, none] at hit
    exact hits x y hne hit (fun h => hx (mem_union_left _ h)) hy
      (away.mono_right (subset_union_right))
  have bound : p ≤ #(H ∪ D) + ∑ i ∈ K, cap f i := by
    calc
      p = ∑ _x : Fin p, 1 := by simp
      _ ≤ ∑ x : Fin p, ((if x ∈ H ∪ D then 1 else 0) + ∑ i ∈ K, f x i) := by
        refine sum_le_sum fun x _ => ?_
        split
        · omega
        · next hx => simpa using reach x hx
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_comm (s := univ) (t := K)]
        simp [cap, -Finset.mem_union]
  have cost : (∑ i ∈ K, cap f i) ≤ 2 * (∑ i, s i) + 2 * #K := by
    calc
      _ ≤ ∑ i ∈ K, (2 * s i + 2) := sum_le_sum fun i _ => capacity i
      _ = 2 * (∑ i ∈ K, s i) + 2 * #K := by
        rw [sum_add_distrib, ← mul_sum]
        simp [mul_comm]
      _ ≤ _ := Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (sum_le_sum_of_subset (subset_univ K))) _
  omega


private theorem ratios (P V E : ℝ) (hp : 0 < P) (hv : P ≤ V) (he : 0 ≤ E)
    (count : 3 * P ≤ 2 * V + E) :
    3/2 ≤ V/P + (E/P)/2 ∧
    1 + 1/(18*(V/P)+8) ≤ 36/35 + (E/P)/100 := by
  have ha : 1 ≤ V/P := (le_div_iff₀ hp).mpr (by simpa using hv)
  have hδ : 0 ≤ E/P := div_nonneg he hp.le
  have h : 3 ≤ 2*(V/P) + E/P := by
    rw [← mul_div_assoc, ← add_div, le_div_iff₀ hp]
    exact count
  constructor
  · linarith
  · have hd : 26 ≤ 18*(V/P)+8 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hd hδ
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith : 0 < 18*(V/P)+8)]
    linarith

/-- Theorem `thm:density`. The error terms in the density and the metric
factor vanish whenever the disjoint collision packing is sublinear. -/
theorem barrier (s : Fin n → ℕ) (b : ℕ) (hp : 8 ≤ p)
    (sym : ∀ x y, e x y = e y x)
    (row : ∀ x, (∑ y, e x y) + ∑ i, f x i = 3)
    (capacity : ∀ i, (∑ x, f x i) ≤ 2 * s i + 2)
    (good : Minority e f) (pack : ∀ Q, Packing e f Q → #Q ≤ b) :
    let a := ((p + ∑ i, s i : ℕ) : ℝ) / p
    let δ := (48 + 20 * (b : ℝ)) / p
    3 * p ≤ 2 * (p + ∑ i, s i) + 48 + 20 * b ∧
      3/2 ≤ a + δ/2 ∧ 1 + 1/(18*a+8) ≤ 36/35 + δ/100 := by
  have h := density e f s b hp sym row capacity good pack
  refine ⟨h, ratios _ _ _ (by exact_mod_cast show 0 < p by omega)
    (by exact_mod_cast Nat.le_add_right p (∑ i, s i)) (by positivity) ?_⟩
  exact_mod_cast (show 3 * p ≤ 2 * (p + ∑ i, s i) + (48 + 20 * b) by omega)

open Filter Topology

theorem limit_of_finite (P V B : ℕ → ℕ)
    (finite : ∀ j, 8 ≤ P j →
      let a := (V j : ℝ) / P j
      let δ := (48 + 20 * (B j : ℝ)) / P j
      3/2 ≤ a + δ/2 ∧ 1 + 1/(18*a+8) ≤ 36/35 + δ/100)
    (large : Tendsto P atTop atTop)
    (thin : Tendsto (fun j => (B j : ℝ) / P j) atTop (𝓝 0)) :
    let a := fun j => (V j : ℝ) / P j
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, 3/2 - ε ≤ a j) ∧
      limsup (fun j => 1 + 1 / (18 * a j + 8)) atTop ≤ 36/35 := by
  intro a
  let δ := fun j => (48 + 20 * (B j : ℝ)) / P j
  have grow : Tendsto (fun j => (P j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp large
  have vanish : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, add_div, mul_div_assoc, mul_zero, add_zero] using
      (grow.const_div_atTop 48).add (thin.const_mul 20)
  have estimates : ∀ᶠ j in atTop,
      3/2 ≤ a j + δ j/2 ∧ 1 + 1/(18*a j+8) ≤ 36/35 + δ j/100 := by
    filter_upwards [large.eventually (eventually_ge_atTop 8)] with j hj
    exact finite j hj
  constructor
  · intro ε hε
    filter_upwards [estimates, vanish.eventually (gt_mem_nhds hε)] with j h hj
    linarith [h.1, show δ j < ε from hj]
  · have toCeiling : Tendsto (fun j => 36/35 + δ j/100) atTop (𝓝 (36/35)) := by
      simpa using (tendsto_const_nhds (x := (36:ℝ)/35)).add (vanish.div_const 100)
    have nn : ∀ᶠ j in atTop, 0 ≤ 1 + 1/(18 * a j + 8) := by
      apply Eventually.of_forall
      intro j
      unfold a
      positivity
    exact (limsup_le_limsup (estimates.mono fun _ h => h.2)
      (isBoundedUnder_of_eventually_ge nn).isCoboundedUnder_le
      toCeiling.isBoundedUnder_le).trans_eq toCeiling.limsup_eq

/-- The asymptotic conclusion of Theorem `thm:density`. -/
theorem framework_limit (P N B : ℕ → ℕ)
    (E : ∀ j, Fin (P j) → Fin (P j) → ℕ)
    (F : ∀ j, Fin (P j) → Fin (N j) → ℕ)
    (S : ∀ j, Fin (N j) → ℕ)
    (sym : ∀ j x y, E j x y = E j y x)
    (row : ∀ j x, (∑ y, E j x y) + ∑ i, F j x i = 3)
    (capacity : ∀ j i, (∑ x, F j x i) ≤ 2 * S j i + 2)
    (good : ∀ j, Minority (E j) (F j))
    (pack : ∀ j Q, Packing (E j) (F j) Q → Q.card ≤ B j)
    (large : Tendsto P atTop atTop)
    (thin : Tendsto (fun j => (B j : ℝ) / P j) atTop (𝓝 0)) :
    let a := fun j => ((P j + ∑ i, S j i : ℕ) : ℝ) / P j
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, 3/2 - ε ≤ a j) ∧
      limsup (fun j => 1 + 1 / (18 * a j + 8)) atTop ≤ 36/35 := by
  apply limit_of_finite P (fun j => P j + ∑ i, S j i) B _ large thin
  exact fun j hj => (barrier (E j) (F j) (S j) (B j) hj (sym j) (row j) (capacity j)
    (good j) (pack j)).2

/-- The density required for a metric gap above one and a half percent. -/
theorem gap_iff_density (a : ℝ) (ha : 0 ≤ a) :
    203/200 < 1 + 1/(18*a+8) ↔ a < 88/27 := by
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity : 0 < 18*a+8)]
  constructor <;> intro h <;> linarith

theorem density_iff_proportion (u w : ℕ) (h : 0 < u+w) :
    (13*(u:ℝ)+20*w)/(4*u+6*w) < 88/27 ↔ 12*w < u := by
  have hp : 0 < 4*(u:ℝ)+6*w := by exact_mod_cast (show 0 < 4*u+6*w by omega)
  rw [div_lt_iff₀ hp, ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro g <;> linarith
/-- Even a zero consistency cost leaves the satisfied row cost of four. -/
theorem row_bound (a : ℝ) (ha : 0 ≤ a) : 1 + 1/(18*a+8) ≤ 9/8 := by
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 18*a+8)]
  linarith

theorem baseline_for_four_thirds (c : ℝ) (hc : 0 < c) :
    4/3 ≤ (c+1/2)/c ↔ c ≤ 3/2 := by
  rw [le_div_iff₀ hc]
  constructor <;> intro h <;> linarith

end TSP.Parity
