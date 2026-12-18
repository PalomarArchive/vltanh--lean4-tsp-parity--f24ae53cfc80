module
public import TSP.Parity.TreeIncidence

@[expose] public section
noncomputable section
namespace Board
open Finset
variable {V E P : Type} [Fintype V] [Fintype E] [Fintype P] {G : Shape V E P}
  {s : E ⊕ P → Bool} {R : Finset V}

open scoped Classical in
def mark (G : Shape V E P) (s : E ⊕ P → Bool) (R : Finset V) : E ⊕ P → ℕ
  | .inl i => if G.left i ∈ R then (s (.inl i)).toNat else 0
  | .inr _ => 0

open scoped Classical in
theorem marked (h : Tally G) (c : Closed G s R) (v : V) :
    G.load (mark G s R) v = if v ∈ R then G.load (fun e => (s e).toNat) v else 0 := by
  classical
  let z (v' : V) := if v' = v then 1 else 0
  let y (v' : V) := if v' ∈ R then z v' else 0
  have eq : (∑ u, G.load (mark G s R) u * z u) =
      ∑ u, G.load (fun e => (s e).toNat) u * y u := by
    rw [h,h]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i _
      by_cases e : s (.inl i) = true
      · have a : G.left i ∈ R ↔ G.right i ∈ R := c.2 (.inl i) e
        simp only [mark,y,a]; split <;> simp
      · simp [mark,Bool.eq_false_iff.mpr e]
    · apply sum_congr rfl
      intro p _
      by_cases e : s (.inr p) = true
      · have a : G.port p ∉ R := c.2 (.inr p) e
        simp [mark,y,a]
      · simp [mark,Bool.eq_false_iff.mpr e]
  simp only [y,z,mul_ite,mul_zero,mul_one,← ite_and] at eq
  by_cases a : v ∈ R
  · simpa [a, show ∀ u, (u ∈ R ∧ u = v) ↔ u = v by simp [a]] using eq
  · simpa [a, show ∀ u, ¬(u ∈ R ∧ u = v) by simp [a]] using eq
end Board

namespace Dense.Tree
open Finset
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
variable {k B : ℕ} {π : Pairing k} {R : Finset (Vertex k)}

def group : Vertex k → Bool × Fin k
  | (b,.inl (u,_)) => (b,u.1.1)
  | (b,.inr (.inl u)) => (b,u.1.1)
  | (b,.inr (.inr u)) => (b,u.1)

abbrev inner (k : ℕ) := Bool × ((Arm k × Bool) ⊕ Arm k ⊕ (Fin k × Fin 141))

theorem group_eq (π : Pairing k) (i : inner k) :
    group (left (.inr i)) = group (right π (.inr i)) := by
  rcases i with ⟨b,⟨u,j⟩|⟨⟨g,i|i⟩,j⟩|⟨g,i⟩⟩ <;> rfl

theorem group_foot (b : Bool) (s : Stub k) : group (foot b s) = (b,s.1) := rfl

variable {s : Link k → Bool}

def part (π : Pairing k) (s : Link k → Bool) (R : Finset (Vertex k)) : Bank k × Bank k :=
  let f := Board.mark (shape π) s R
  let a : Bank k := fun e => decide (f (.inl (.inl e)) = 1)
  (a, a ∘ π.symm)

theorem part_agrees (π : Pairing k) (s : Link k → Bool) (R : Finset (Vertex k)) :
    agrees π (part π s R).1 (part π s R).2 := by
  intro e
  simp [part]

theorem boundary_degree (π : Pairing k) (s : Link k → Bool) (R : Finset (Vertex k))
    (b : Bool) (g : Fin k) :
    let f := Board.mark (shape π) s R
    let z (v : Vertex k) := if group v = (b,g) then 1 else 0
    (∑ e, f (.inl (.inl e)) * (z (foot true e) + z (foot false (π e)))) =
      degree (if b then (part π s R).1 else (part π s R).2) g := by
  classical
  let f := Board.mark (shape π) s R
  have small (e : Stub k) : f (.inl (.inl e)) ≤ 1 := by
    simp only [f,Board.mark]; cases s (.inl (.inl e)) <;> split <;> decide
  have counts (u : Stub k → Stub k) :
      (∑ q, f (.inl (.inl (u (g,q))))) =
        degree (fun e => decide (f (.inl (.inl (u e))) = 1)) g := by
    rw [degree,card_filter]
    exact sum_congr rfl fun j _ => by
      simp only [decide_eq_true_eq]
      have := small (u (g,j)); split <;> omega
  dsimp only
  cases b
  · rw [← Equiv.sum_comp π.symm]
    simp only [group_foot,Prod.mk.injEq,Bool.true_eq_false,false_and,↓reduceIte,
      Bool.false_eq_true, true_and,Equiv.apply_symm_apply,zero_add,Fintype.sum_prod_type]
    simp only [mul_ite,mul_one,mul_zero,← ite_sum_zero,Finset.sum_ite_eq',mem_univ,↓reduceIte]
    exact counts π.symm
  · simp only [group_foot,Prod.mk.injEq,Bool.false_eq_true,false_and,↓reduceIte,
      true_and,add_zero,Fintype.sum_prod_type]
    simp only [mul_ite,mul_one,mul_zero,← ite_sum_zero,Finset.sum_ite_eq',mem_univ,↓reduceIte]
    exact counts id

variable {T : Board.Signed (shape π) (2842*k)} {d : Bool}
abbrev chosen (T : Board.Signed (shape π) (2842*k)) (d : Bool) (e : Link k) := T.sign e == d

theorem no_singleton (c : Board.Closed (shape π) (chosen T d) R) (b : Bool) (g : Fin k) :
    let p := part π (chosen T d) R
    degree (if b then p.1 else p.2) g ≠ 1 := by
  classical
  let f := Board.mark (shape π) (chosen T d) R
  let z (v : Vertex k) := if group v = (b,g) then 1 else 0
  have l : (∑ v, (shape π).load f v * z v) = 2 * ∑ v ∈ R, z v := by
    rw [← sum_filter_of_ne (p := fun v => v ∈ R),filter_mem_eq_inter,univ_inter,mul_sum]
    · apply sum_congr rfl
      intro v hv
      rw [show (shape π).load f v = 2 from (Board.marked (tally π) c v).trans
        ((ite_eq_left hv).trans (T.balanced d v))]
    · intro v _ hv
      by_contra h
      apply hv
      rw [show (shape π).load f v = 0 from (Board.marked (tally π) c v).trans (ite_eq_right h), zero_mul]
  have a := tally π f z
  rw [l,Fintype.sum_sum_type] at a
  have port (p : Bill.Port k) : f (.inr p) = 0 := rfl
  have inn (i : inner k) : z ((shape π).left (.inr i)) = z ((shape π).right (.inr i)) := by
    simp only [z,shape,group_eq π i]
  have u := boundary_degree π (chosen T d) R b g
  dsimp only at u ⊢
  have eq : (∑ i : inner k, f (.inl (.inr i)) *
      (z ((shape π).left (.inr i)) + z ((shape π).right (.inr i)))) =
      2 * ∑ i : inner k, f (.inl (.inr i)) * z ((shape π).right (.inr i)) := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; rw [inn]; ring
  rw [eq] at a
  simp only [port,zero_mul,sum_const_zero,add_zero] at a
  rw [← u]
  intro one
  change (∑ i : Stub k, f (.inl (.inl i)) *
    (z ((shape π).left (.inl i)) + z ((shape π).right (.inl i)))) = 1 at one
  rw [one] at a
  omega

theorem positive (c : Board.Closed (shape π) (chosen T d) R) :
    0 < weight (part π (chosen T d) R).1 := by
  classical
  let f := Board.mark (shape π) (chosen T d) R
  have small (e : Link k) : f e ≤ 1 := by
    cases e with
    | inl i =>
      simp only [f,Board.mark]
      cases chosen T d (.inl i) <;> split <;> decide
    | inr p => exact Nat.zero_le _
  have load_eq (v : Vertex k) : load π f v = if v ∈ R then 2 else 0 := by
    have h := Board.marked (tally π) c v
    exact h.trans (by rw [show (shape π).load (fun e => (chosen T d e).toNat) v = 2
                           from T.balanced d v]; split_ifs <;> rfl)
  by_contra! h
  have zero (e : Stub k) : f (.inl (.inl e)) = 0 := by
    have a := small (.inl (.inl e))
    by_contra hn
    have z : e ∈ support (part π (chosen T d) R).1 :=
      mem_filter.mpr ⟨mem_univ _,decide_eq_true (show f (.inl (.inl e)) = 1 by omega)⟩
    exact (not_lt_of_ge h) (card_pos.mpr ⟨_,z⟩)
  have leaf_zero (b : Bool) (u : Arm k) (j : Bool) :
      leaf b u j ∉ R ∧ f (twig b u j) = 0 := by
    have z := load_eq (leaf b u j)
    change f (twig b u j) + (∑ t, f (pin π b u j t)) = _ at z
    simp only [pin,zero,sum_const_zero,add_zero] at z
    have := small (twig b u j)
    split at z
    · omega
    · exact ⟨by assumption,z⟩
  have node_zero (b : Bool) (u : Arm k) : node b u ∉ R ∧ f (branch b u) = 0 := by
    have z := load_eq (node b u)
    change 0 + f (branch b u) + (∑ j, f (twig b u j)) = _ at z
    simp only [(leaf_zero b u _).2,sum_const_zero,add_zero,zero_add] at z
    have := small (branch b u)
    split at z
    · omega
    · exact ⟨by assumption,z⟩
  obtain ⟨⟨b,⟨u,j⟩|u|⟨g,i|⟨i,t⟩⟩⟩,mem⟩ := c.1
  · exact (leaf_zero b u j).1 mem
  · exact (node_zero b u).1 mem
  · have z := (load_eq _).trans (ite_eq_left mem)
    change (∑ j, f (branch b (four g i j))) = 2 at z
    simp [(node_zero b _).2] at z
  · have z := (load_eq _).trans (ite_eq_left mem)
    change f (bridge b g i) + (∑ j : Fin 3,
      f (branch b (six g i (if t then ⟨j.val+3,by omega⟩ else ⟨j.val,by omega⟩)))) = 2 at z
    simp only [(node_zero b _).2,sum_const_zero,add_zero] at z
    have := small (bridge b g i)
    omega

theorem region (c : Board.Closed (shape π) (chosen T d) R) :
    Island π (part π (chosen T d) R) :=
  ⟨part_agrees _ _ _,positive c,no_singleton c true,no_singleton c false⟩

/-- A closed piece selects a nonempty set of matching edges, of even
degree at each group. Disjoint pieces select disjoint sets. -/
theorem sparse (h : Thin π B) (T : Board.Signed (shape π) (2842*k)) (d : Bool) :
    Board.Sparse (shape π) (chosen T d) B k := by
  classical
  intro P closed dis
  let f := part π (chosen T d)
  have hit {R : Finset (Vertex k)} {e : Stub k} (he : e ∈ support (f R).1) :
      foot true e ∈ R := by
    have u : Board.mark (shape π) (chosen T d) R (.inl (.inl e)) = 1 :=
      of_decide_eq_true (mem_filter.mp he).2
    simp only [Board.mark] at u
    split at u
    · assumption
    · contradiction
  have dd : (P : Set (Finset (Vertex k))).PairwiseDisjoint (fun R => support (f R).1) := by
    intro R hR S hS ne
    exact disjoint_left.mpr fun _ a b => disjoint_left.mp (dis hR hS ne) (hit a) (hit b)
  have inj : Set.InjOn f ↑P := by
    intro R hR S hS eq
    by_contra ne
    have d : Disjoint (support (f R).1) (support (f S).1) := dd hR hS ne
    rw [← eq,disjoint_self] at d
    have u : 0 < (support (f R).1).card := positive (closed _ hR)
    simp [d] at u
  rw [← card_image_of_injOn inj]
  apply h
  · intro a ha
    obtain ⟨R,hR,rfl⟩ := mem_image.mp ha
    exact region (closed _ hR)
  · intro a ha b hb ne
    obtain ⟨R,hR,rfl⟩ := mem_image.mp ha
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hb
    exact dd hR hS (fun e => ne (congrArg f e))

theorem exit (π : Pairing k) (R : Finset (Vertex k)) (hr : R.Nonempty) :
    ∃ e, ¬ Board.internal (shape π) e R := by
  by_contra! h
  have hn (b : Bool) (u : Arm k) : node b u ∉ R := h (.inr (b,u))
  have hh (b : Bool) (u : Arm k) : hub b (center u) ∉ R :=
    fun H => hn b u ((show node b u ∈ R ↔ hub b (center u) ∈ R from h (branch b u)).mpr H)
  obtain ⟨⟨b,⟨u,j⟩|u|⟨g,i|⟨i,t⟩⟩⟩,mem⟩ := hr
  · exact hn b u ((show leaf b u j ∈ R ↔ node b u ∈ R from h (twig b u j)).mp mem)
  · exact hn b u mem
  · exact hh b (four g i 0) mem
  · cases t
    · exact hh b (six g i 0) mem
    · exact hh b (six g i 3) mem
end Dense.Tree
