module
public import TSP.Parity.SingleLabels

@[expose] public section
noncomputable section
namespace Single
open Finset Dense.Draw
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 2048
variable {k B : ℕ} {π : Pairing 19 k} {s : Link k → Bool} {R : Finset (Vertex k)}

def pick (π : Pairing 19 k) (s : Link k → Bool) (R : Finset (Vertex k)) :=
  fun e => decide (Board.mark (shape π) s R e = 1)

theorem marked_bit (π : Pairing 19 k) (s : Link k → Bool) (R : Finset (Vertex k)) (e : Link k) :
    (pick π s R e).toNat = Board.mark (shape π) s R e := by
  have h : Board.mark (shape π) s R e ≤ 1 := by
    cases e with
    | inl i => simp only [Board.mark]; split; exact Bool.toNat_le _; omega
    | inr _ => exact Nat.zero_le _
  unfold pick
  rcases show Board.mark (shape π) s R e = 0 ∨ Board.mark (shape π) s R e = 1 by omega with a|a <;> simp [a]

def part (π : Pairing 19 k) (s : Link k → Bool) (R : Finset (Vertex k)) :
    Bank 19 k × Bank 19 k :=
  (bank π (pick π s R) true,bank π (pick π s R) false)

variable {T : Board.Signed (shape π) (3*k)} {d : Bool}
abbrev active (T : Board.Signed (shape π) (3*k)) (d : Bool) (e : Link k) := T.sign e == d

theorem charge (c : Board.Closed (shape π) (active T d) R) (v : Vertex k) :
    (shape π).load (Board.mark (shape π) (active T d) R) v = if v ∈ R then 2 else 0 := by
  rw [Board.marked (tally π) c]
  have := T.balanced d v
  unfold active
  rw [this]; split_ifs <;> rfl

theorem no_singleton (c : Board.Closed (shape π) (active T d) R) (b : Bool) (i : Fin k) :
    degree (bank π (pick π (active T d) R) b) i ≠ 1 := by
  let f := Board.mark (shape π) (active T d) R
  let r := (b,i)
  have h := local_sum (f ∘ pin π r) (f ∘ twig r) (f ∘ out r) (fun _ => 1)
  have p (j : Fin 3) : f (out r j) = 0 := rfl
  have eq (j : Fin 10) : load (f ∘ pin π r) (f ∘ twig r) (f ∘ out r) j =
      2*(if (r,j) ∈ R then 1 else 0) :=
    (charge c (r,j)).trans (by split <;> rfl)
  simp only [eq,mul_one,Function.comp_apply,p,sum_const_zero,add_zero,← mul_sum,
    ← sum_mul] at h
  have a : degree (bank π (pick π (active T d) R) b) i = ∑ j, f (pin π r j) := by
    rw [degree,card_filter]
    apply sum_congr rfl
    intro j _
    unfold f
    rw [← marked_bit π (active T d) R (pin π r j)]
    unfold bank
    change (if pick π (active T d) R (pin π r j) then 1 else 0) = _
    cases pick π (active T d) R (pin π r j) <;> rfl
  omega

theorem no_tree (t : Fin 9 → ℕ) (u : ∀ i, t i ≤ 1)
    (h : ∀ i, load (fun _ => 0) t (fun _ => 0) i % 2 = 0) (v : Fin 10) :
    load (fun _ => 0) t (fun _ => 0) v = 0 := by
  have step (i : Fin 9) (a : t i % 2 = 0) : t i = 0 := by have := u i; omega
  have a := step 0 (by simpa [load] using h 0)
  have b := step 1 (by simpa [load] using h 1)
  have c := step 2 (by simpa [load] using h 2)
  have d := step 3 (by simpa [load] using h 3)
  have e := step 4 (by simpa [load] using h 4)
  have f := step 5 (by simpa [load,a,b] using h 5)
  have g := step 6 (by simpa [load,c,d] using h 6)
  have i := step 7 (by simpa [load,f] using h 7)
  have j := step 8 (by simpa [load,g] using h 8)
  fin_cases v <;> simp [load,a,b,c,d,e,f,g,i,j]

theorem positive (c : Board.Closed (shape π) (active T d) R) :
    0 < weight (part π (active T d) R).1 := by
  by_contra! h
  let f := Board.mark (shape π) (active T d) R
  have zero (e : Stub 19 k) : f (.inl (.inl e)) = 0 := by
    rw [show f (.inl (.inl e)) = _ from (marked_bit π (active T d) R (.inl (.inl e))).symm]
    cases a : pick π (active T d) R (.inl (.inl e))
    · rfl
    have : e ∈ support (part π (active T d) R).1 := mem_filter.mpr ⟨mem_univ _,a⟩
    exact False.elim (h.not_gt (card_pos.mpr ⟨_,this⟩))
  obtain ⟨⟨r,i⟩,hi⟩ := c.1
  have l (j : Fin 10) : load (fun _ => 0) (f ∘ twig r) (fun _ => 0) j =
      if (r,j) ∈ R then 2 else 0 := by
    have z : f ∘ pin π r = fun _ => 0 := funext fun _ => zero _
    rw [← z]
    exact charge c (r,j)
  have u (i : Fin 9) : (f ∘ twig r) i ≤ 1 :=
    (marked_bit π (active T d) R (twig r i)).symm.trans_le (Bool.toNat_le _)
  have t := no_tree _ u (fun j => by rw [l]; split <;> decide) i
  rw [l,ite_eq_left hi] at t
  contradiction

theorem region (c : Board.Closed (shape π) (active T d) R) :
    Island π (part π (active T d) R) :=
  ⟨fits π (pick π (active T d) R),positive c,no_singleton c true,no_singleton c false⟩

theorem sparse (h : Thin π B) (T : Board.Signed (shape π) (3*k)) (d : Bool) :
    Board.Sparse (shape π) (active T d) B k := by
  classical
  intro P closed dis
  let f := part π (active T d)
  have hit {R : Finset (Vertex k)} {e : Stub 19 k} (he : e ∈ support (f R).1) :
      ((true,e.1),foot e.2) ∈ R := by
    have u : Board.mark (shape π) (active T d) R (.inl (.inl e)) = 1 :=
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

end Single
