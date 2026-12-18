module
public import Parity.Count

@[expose] public section
noncomputable section
open Finset
namespace Star
variable {k n : ℕ}
set_option maxHeartbeats 1500000

section
variable {J : Type} (src dst : J → Stub k)

def hit (S : Finset J) : Finset (Pairing k) :=
  univ.filter fun p => ∀ i ∈ S, p (src i) = dst i

theorem hit_mem {π : Pairing k} (S : Finset J) (h : ∀ j, π (src j) = dst j) :
    π ∈ hit src dst S := mem_filter.mpr ⟨mem_univ _, fun j _ => h j⟩

/-- Free images of one slot by precomposition with a transposition.
    The new permutation determines the swapped slot uniquely. -/
theorem hit_step [DecidableEq J] (inj : Function.Injective src)
    (i : J) (s : Finset J) (hi : i ∉ s) :
    #(hit src dst (insert i s)) * (9*k-s.card) ≤ #(hit src dst s) := by
  let F := (s.image src)ᶜ
  let H := hit src dst (insert i s)
  let swap (a : Stub k) := Equiv.swap (src i) a
  let g (p : Pairing k × Stub k) := (swap p.2).trans p.1
  have maps : Set.MapsTo g ↑(H ×ˢ F) ↑(hit src dst s) := by
    rintro ⟨p,a⟩ h
    obtain ⟨hp,ha⟩ := mem_product.mp h
    have h' := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
    have hji : src j ≠ src i := fun e => hi (inj e ▸ hj)
    have hja : src j ≠ a := fun e => (mem_compl.mp ha) (mem_image.mpr ⟨j,hj,e⟩)
    change p (Equiv.swap (src i) a (src j)) = _
    rw [Equiv.swap_apply_of_ne_of_ne hji hja]
    exact h' j (mem_insert_of_mem hj)
  have injs : Set.InjOn g ↑(H ×ˢ F) := by
    rintro ⟨p,a⟩ hp ⟨q,b⟩ hq eq
    have at_dst (r : Pairing k) (u : Stub k) (h : (r,u) ∈ H ×ˢ F) :
        g (r,u) u = dst i := by
      change r (Equiv.swap (src i) u u) = _
      rw [Equiv.swap_apply_right]
      exact (mem_filter.mp (mem_product.mp h).1).2 i (mem_insert_self _ _)
    have e := at_dst _ _ hp
    rw [eq] at e
    have ab := (g (q,b)).injective (e.trans (at_dst _ _ hq).symm)
    change a = b at ab
    subst b
    have pq : p = q := by
      apply Equiv.ext
      intro x
      obtain ⟨y,rfl⟩ := (swap a).surjective x
      exact congrArg (fun t : Pairing k => t y) eq
    rw [pq]
  have h := card_le_card_of_injOn _ maps injs
  rw [card_product, show F.card = 9*k-s.card from by
    rw [show F = (s.image src)ᶜ from rfl, card_compl, stub_card, card_image_of_injective s inj]] at h
  exact h

theorem hit_bound [Fintype J] (inj : Function.Injective src) (size : Fintype.card J ≤ 8*k)
    (S : Finset J) : (hit src dst S).card * k^S.card ≤ Fintype.card (Pairing k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero, mul_one]
    exact card_le_univ _
  | @insert i s hi ih =>
    have b : k ≤ 9*k - s.card := by have := card_le_univ s; omega
    rw [card_insert_of_notMem hi, pow_succ', ← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ b)
      (hit_step src dst inj i s hi))) ih
end

/-- An occurrence in a closed trail is specified by a star index and
    two of its nine sockets. The two sides alternate. -/
abbrev Visit (k : ℕ) := Fin k × (I × I) × (I × I)
abbrev Route (k n : ℕ) := Fin n → Visit k × Visit k

def advance (i : Fin n) : Fin n := ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def left (r : Route k n) (j : Fin n × Bool) : Stub k :=
  let v := (r j.1).1
  (v.1, if j.2 then v.2.2 else v.2.1)

def right (r : Route k n) (j : Fin n × Bool) : Stub k :=
  if j.2 then ((r j.1).2.1, (r j.1).2.2.1)
  else ((r (advance j.1)).2.1, (r (advance j.1)).2.2.2)

/-- Equality of all matched incidences and no reuse of a matching edge.
    Repeated visits to a star are allowed. -/
def Live (π : Pairing k) (r : Route k n) : Prop :=
  Function.Injective (left r) ∧ ∀ j, π (left r j) = right r j

open scoped Classical in
def active (π : Pairing k) (n : ℕ) := univ.filter (fun r : Route k n => Live π r)

theorem route_bound (r : Route k n) (hn : n ≤ 4*k) :
    (∑ π : Pairing k, if π ∈ hit (left r) (right r) univ then 1 else 0 : ℕ) *
      k^(2*n) ≤ Fintype.card (Pairing k) ∨ ¬Function.Injective (left r) := by
  by_cases h : Function.Injective (left r)
  · left
    have hh := hit_bound (left r) (right r) h (by simp; omega) univ
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm n] at hh
    simpa [sum_boole] using hh
  · exact Or.inr h

theorem expected (hk : 0 < k) (hn : n ≤ 4*k) :
    (∑ π : Pairing k, (active π n).card) ≤
      6561^n * Fintype.card (Pairing k) := by
  classical
  have each (r : Route k n) :
      (∑ π : Pairing k, if Live π r then 1 else 0 : ℕ) * k^(2*n) ≤
        Fintype.card (Pairing k) := by
    rcases route_bound r hn with h|h
    · refine le_trans ?_ h
      · apply Nat.mul_le_mul_right; apply sum_le_sum; intro π _
        by_cases t : Live π r
        · have u : π ∈ hit (left r) (right r) univ := hit_mem _ _ _ t.2
          simp only [t, u, ↓reduceIte, le_refl]
        · simp [t]
    · simp [Live, h]
  have bound := sum_le_sum (s := univ) (fun r _ => each r)
  rw [← sum_mul, sum_comm, sum_const, card_univ, smul_eq_mul] at bound
  have cr : Fintype.card (Route k n) = 6561^n * k^(2*n) := by
    simp only [Route, Visit, I, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    rw [pow_mul, ← mul_pow]
    congr 1
    ring
  rw [cr, mul_right_comm, mul_assoc] at bound
  simp only [sum_boole, Nat.cast_id] at bound
  unfold active
  apply le_of_mul_le_mul_right _ (show 0 < k^(2*n) by positivity)
  rw [mul_assoc]
  exact bound

end Star
