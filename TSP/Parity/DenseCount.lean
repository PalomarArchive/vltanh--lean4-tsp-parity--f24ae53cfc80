module
public import TSP.Parity.DenseSpec

@[expose] public section
noncomputable section
open Finset
namespace Dense.Draw
variable {width k : ℕ}

theorem stub_card (width k : ℕ) : Fintype.card (Stub width k) = width*k := by
  simp [Stub, Nat.mul_comm]

private theorem tally {X : Type} [Fintype X] (s : X → Bool) :
    (univ.filter fun x => s x).card = ∑ x, if s x then (1:ℕ) else 0 := by
  rw [sum_boole, Nat.cast_id]

theorem weight_sum (s : Bank width k) : weight s = ∑ i, degree s i := by
  unfold weight support degree
  simp only [tally]
  rw [Fintype.sum_prod_type]

theorem agrees_weight {π : Pairing width k} {s t : Bank width k} (h : agrees π s t) :
    weight s = weight t := by
  unfold weight support
  rw [tally, tally]
  exact Fintype.sum_equiv π _ _ (fun e => by rw [h e])

private theorem move {A B : Finset (Stub width k)} (h : A.card = B.card) :
    ∃ e : Pairing width k, ∀ x, x ∈ A ↔ e x ∈ B := by
  let f := Fintype.equivOfCardEq (α := ↥A) (β := ↥B) (by simpa using h)
  let g := Fintype.equivOfCardEq (α := {x // x ∉ A}) (β := {x // x ∉ B})
    (by simp [Fintype.card_subtype_compl, h])
  let e := (Equiv.sumCompl (· ∈ A)).symm.trans
    ((Equiv.sumCongr f g).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨e, fun x => ?_⟩
  by_cases hx : x ∈ A
  · simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx]
    exact iff_of_true hx (f ⟨x,hx⟩).property
  · simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx]
    exact iff_of_false hx (g ⟨x,hx⟩).property

open scoped Classical in
def compatible (s t : Bank width k) := univ.filter fun π : Pairing width k => agrees π s t

/-- Transport the right support to any set of the same size. The resulting
    permutation determines that set and hence the initial permutation. -/
theorem matching (s t : Bank width k) :
    (compatible s t).card * (width*k).choose (weight t) ≤ Fintype.card (Pairing width k) := by
  classical
  let S := univ.powersetCard (α := Stub width k) (weight t)
  have hs (B : ↥S) : (support t).card = B.val.card := (mem_powersetCard.mp B.property).2.symm
  choose e he using fun B => move (hs B)
  let lift : ↥(compatible s t) × ↥S → Pairing width k := fun p => p.1.val.trans (e p.2)
  have key (p : ↥(compatible s t) × ↥S) (x : Stub width k) :
      x ∈ support s ↔ lift p x ∈ p.2.val := by
    have h : agrees p.1.val s t := (mem_filter.mp p.1.property).2
    rw [show lift p x = e p.2 (p.1.val x) from rfl, ← he]
    simp only [support, mem_filter, mem_univ, h x]
  have inj : Function.Injective lift := by
    rintro ⟨a,A⟩ ⟨b,B⟩ heq
    have eAB : A = B := by
      apply Subtype.ext
      ext z
      obtain ⟨x,rfl⟩ := (lift (b,B)).surjective z
      rw [← heq, ← key (a,A) x, key (b,B) x]
      rw [heq]
    subst B
    have hab : a = b := Subtype.ext (Equiv.ext fun x =>
      (e A).injective (congrArg (fun p : Pairing width k => p x) heq))
    rw [hab]
  have h := Fintype.card_le_of_injective lift inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at h
  unfold S at h
  rw [card_powersetCard, card_univ, stub_card] at h
  exact h

open scoped Classical in
def hits (π : Pairing width k) (S : Finset (Bank width k × Bank width k)) :=
  (S.filter fun a => agrees π a.1 a.2).card

theorem count_hits (S : Finset (Bank width k × Bank width k)) :
    (∑ π : Pairing width k, hits π S) = ∑ a ∈ S, (compatible a.1 a.2).card := by
  classical
  have h := sum_comm (s := (univ : Finset (Pairing width k))) (t := S)
    (f := fun π a => if agrees π a.1 a.2 then (1:ℕ) else 0)
  simpa only [sum_boole, Nat.cast_id, hits, compatible] using h

theorem count_class (P : Bank width k → Bank width k → Prop) (j : ℕ) :
    (∑ π : Pairing width k, hits π (classSet P j)) * (width*k).choose j ≤
      (classSet P j).card * Fintype.card (Pairing width k) := by
  classical
  rw [count_hits, sum_mul]
  have c : ∑ _a ∈ classSet P j, Fintype.card (Pairing width k) =
      (classSet P j).card * Fintype.card (Pairing width k) := by rw [sum_const, smul_eq_mul]
  rw [← c]
  apply sum_le_sum
  intro a ha
  have h := matching a.1 a.2
  rw [(mem_filter.mp ha).2.2.1] at h
  exact h
end Dense.Draw

namespace Dense
theorem stub_card (k : ℕ) : Fintype.card (Stub k) = 17052*k := Draw.stub_card _ _
end Dense
