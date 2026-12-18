module
public import TSP.Parity.Decision

@[expose] public section
noncomputable section
namespace Journey
variable {X : Type}

/-- The extra city is a copy of the root at distance one from it. -/
def terminal (d : X → X → ℕ) (root : X) : Option X → Option X → ℕ
  | none, none => 0
  | none, some y => max 1 (d root y)
  | some x, none => max 1 (d x root)
  | some x, some y => d x y

/-- The order lists the interior cities of a Hamiltonian path from s to t. -/
def Path (s t : X) (order : List X) : Prop :=
  s ≠ t ∧ order.Nodup ∧ s ∉ order ∧ t ∉ order ∧
    ∀ x, x = s ∨ x = t ∨ x ∈ order

def PathGap (p q r M : ℕ) (yes no : Prop) (d : X → X → ℕ) (s t : X) : Prop :=
  Metric d ∧
  (yes → ∃ o, Path s t o ∧ fare d s o t ≤ (80*r+8)*M) ∧
  (no → ∀ o, Path s t o → 81*r*M ≤ fare d s o t + 108*M) ∧
  ∀ o, Path s t o →
    (∀ u, Path s t u → q * fare d s o t ≤ p * fare d s u t) →
    (yes → q * fare d s o t ≤ p * ((80*r+8)*M)) ∧
    (no → p * ((80*r+8)*M) < q * fare d s o t)
end Journey

namespace Star
open Journey
set_option synthInstance.maxSize 2048

/-- The same template gives both metric reductions. A nonempty input
    ensures that a tour visits a city distinct from the hub. -/
def PathReduction (p q : ℕ) : Prop :=
  ∃ l : ℕ, 3 ≤ l+1 ∧ p*(80*(l+1)+8) + 108*q < q*(81*(l+1)) ∧
    ∀ D : ℕ, 0 < D → ∃ K : ℕ, ∀ t ≥ K, 0 < t ∧
      ∃ T : Template (2*(t*D)), MetricGap (D:=D) l t T ∧ Decides (D:=D) p q l t T ∧
      ∀ {m n : ℕ}, 0 < m → ∀ A : XOR m n D,
        let r := l+1
        let M := 4*t*m
        let k := 2*(t*D)
        let d := output T (balanceXOR A t) l
        let root := hubCity n M k l
        Fintype.card (Option (City n M k l)) = 2 + 28*r*M ∧
        PathGap p q r M (∃ x, r*errors A x ≤ m) (∀ x, r*m ≤ 2*r*errors A x + 2*m)
          (terminal d root) (some root) none
end Star

namespace Journey
variable {X : Type} {d : X → X → ℕ} {root : X}

theorem terminal_metric (h : Metric d) (root : X) : Metric (terminal d root) := by
  obtain ⟨diag, symm, tri⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | x) (_ | y) <;> simp [terminal, diag]
  · rintro (_ | x) (_ | y) <;> simp only [terminal]
    · rw [symm]
    · rw [symm]
    · exact symm _ _
  · rintro (_ | x) (_ | y) (_ | z) <;> simp only [terminal]
    · omega
    · omega
    · omega
    · have := tri root y z
      omega
    · omega
    · have := tri x root z
      omega
    · have := tri x y root
      omega
    · exact tri x y z

theorem path_map (l : List X) : Path (some root) none (l.map some) ↔ Tour root l := by
  simp [Path, Tour, List.nodup_map_iff (Option.some_injective X), Option.forall]

theorem path_order {o : List (Option X)} (h : Path (some root) none o) :
    ∃ l, Tour root l ∧ o = l.map some := by
  have extract (u : List (Option X)) (hn : none ∉ u) : ∃ l : List X, u = l.map some := by
    induction u with
    | nil => exact ⟨[], rfl⟩
    | cons x xs ih =>
      cases x with
      | none => simp at hn
      | some y =>
        obtain ⟨l, rfl⟩ := ih (fun mem => hn (List.mem_cons_of_mem _ mem))
        exact ⟨y :: l, rfl⟩
  obtain ⟨l, rfl⟩ := extract o h.2.2.2.1
  exact ⟨l, (path_map _).mp h, rfl⟩

/-- With a nonempty interior list, the last step to the terminal costs
    exactly as much as the return to the root. -/
theorem terminal_fare [Nontrivial X] (hd : Metric d) {o : List X} (h : Tour root o) :
    fare (terminal d root) (some root) (o.map some) none = fare d root o root := by
  have aux (l : List X) (x : X) (fresh : root ∉ l) (ne : x ≠ root ∨ l ≠ []) :
      fare (terminal d root) (some x) (l.map some) none = fare d x l root := by
    induction l generalizing x with
    | nil =>
      have diff := ne.resolve_right (by simp)
      have pos : 1 ≤ d x root := Nat.pos_of_ne_zero (fun e => diff ((hd.1 _ _).mp e))
      exact max_eq_right pos
    | cons a l ih =>
      simp only [List.mem_cons, not_or] at fresh
      simp only [List.map_cons, fare, terminal, ih a fresh.2 (.inl (Ne.symm fresh.1))]
  apply aux o root h.2.1
  obtain ⟨x, hx⟩ := exists_ne root
  have mem := (h.2.2 x).resolve_left hx
  exact .inr (by rintro rfl; simp at mem)

theorem path_gap [Nontrivial X] {yes no : Prop} {p q r M : ℕ}
    (hd : Metric d)
    (small : yes → ∃ o, Tour root o ∧ fare d root o root ≤ (80*r+8)*M)
    (large : no → ∀ o, Tour root o → 81*r*M ≤ fare d root o root + 108*M)
    (test : ∀ o, Tour root o →
      (∀ u, Tour root u → q * fare d root o root ≤ p * fare d root u root) →
      (yes → q * fare d root o root ≤ p * ((80*r+8)*M)) ∧
      (no → p * ((80*r+8)*M) < q * fare d root o root)) :
    PathGap p q r M yes no (terminal d root) (some root) none := by
  refine ⟨terminal_metric hd root, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨o, ho, cost⟩ := small y
    exact ⟨o.map some, (path_map _).mpr ho, (terminal_fare hd ho).trans_le cost⟩
  · intro n o ho
    obtain ⟨l, hl, rfl⟩ := path_order ho
    rw [terminal_fare hd hl]
    exact large n l hl
  intro o ho approx
  obtain ⟨l, hl, rfl⟩ := path_order ho
  rw [terminal_fare hd hl] at approx ⊢
  apply test l hl
  intro u hu
  have h := approx _ ((path_map _).mpr hu)
  rw [terminal_fare hd hu] at h
  exact h
end Journey

namespace Star
open Journey
set_option synthInstance.maxSize 2048

/-- **Prescribed endpoints** (`thm:path`). The duplicate hub preserves
    every tour fare, hence both gap bounds and the comparison test. -/
theorem path_reduction (p q : ℕ) (hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    PathReduction p q := by
  obtain ⟨l, hl, sep, hd⟩ := reduction p q hp hq ratio
  refine ⟨l, hl, sep, fun D hD => ?_⟩
  obtain ⟨K, hk⟩ := hd D hD
  refine ⟨K, fun t ht => ?_⟩
  obtain ⟨pos, T, gap, test⟩ := hk t ht
  refine ⟨pos, T, gap, test, ?_⟩
  intro m n hm A
  dsimp only
  obtain ⟨met, cities, _, _, small, large⟩ := gap A
  have : Nontrivial (City n (4*t*m) (2*(t*D)) l) := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    rw [cities]
    exact Nat.lt_add_of_pos_right (by positivity)
  refine ⟨?_, path_gap met small large (test hm A)⟩
  rw [Fintype.card_option, cities]
  omega
end Star
