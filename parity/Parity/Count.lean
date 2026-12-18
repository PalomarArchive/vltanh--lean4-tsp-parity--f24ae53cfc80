module
public import Parity.Base

@[expose] public section
noncomputable section
open Finset
namespace Star

variable {k : ℕ}
private theorem count_filter {α : Type} (f : α → Bool) (l : Finset α) :
    (l.filter fun x => f x).card = ∑ x ∈ l, (f x).toNat := by
  have hb (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simp only [hb, sum_boole, Nat.cast_id]

def support (s : Bank k) : Finset (Stub k) := univ.filter (fun e => readBit s e)

theorem card_support (s : Bank k) : (support s).card = weight s := by
  unfold support weight
  rw [count_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  unfold ones
  refine sum_congr rfl fun j _ => ?_
  simp only [Fin.sum_univ_three, readBit, count3]

theorem agrees_weight {π : Pairing k} {s t : Bank k} (h : agrees π s t) :
    weight s = weight t := by
  rw [← card_support, ← card_support]
  unfold support
  rw [count_filter, count_filter]
  exact Fintype.sum_equiv π _ _ (fun e => by rw [h e])

theorem stub_card (k : ℕ) : Fintype.card (Stub k) = 9*k := by
  simp [Stub, I, Nat.mul_comm]

private theorem move {α : Type} [Fintype α] [DecidableEq α] {A B : Finset α}
    (h : A.card = B.card) : ∃ e : Equiv.Perm α, ∀ x, x ∈ A ↔ e x ∈ B := by
  classical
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
def compatible (s t : Bank k) : Finset (Pairing k) := univ.filter (fun π => agrees π s t)

/-- Every placement of the target support admits a disjoint copy of the
    compatible permutations. This gives the needed reciprocal binomial bound. -/
theorem matching (s t : Bank k) :
    (compatible s t).card * (9*k).choose (weight t) ≤ Fintype.card (Pairing k) := by
  classical
  let S := univ.powersetCard (α := Stub k) (weight t)
  have hs (B : ↥S) : (support t).card = B.val.card := by
    rw [card_support, (mem_powersetCard.mp B.property).2]
  choose e he using fun B => move (hs B)
  let lift : ↥(compatible s t) × ↥S → Pairing k := fun p => p.1.val.trans (e p.2)
  have key (p : ↥(compatible s t) × ↥S) (x : Stub k) :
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
      (e A).injective (congrArg (fun p : Pairing k => p x) heq))
    rw [hab]
  have h := Fintype.card_le_of_injective lift inj
  simpa only [Fintype.card_prod, Fintype.card_coe, S, card_powersetCard,
    card_univ, I, Fintype.card_fin, show k*(3*3) = 9*k by omega] using h

end Star
