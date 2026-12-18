module
public import TSP.Parity.DenseCount

@[expose] public section
noncomputable section
open Finset
namespace Dense.Draw
variable {width k j B : ℕ}

def light (width : ℕ) (k j : ℕ) : Finset (Bank width k) :=
  univ.filter fun s => (∀ i, degree s i ≠ 1) ∧ weight s = j

abbrev Pattern (width : ℕ) := Fin width → Bool
def patterns (width : ℕ) := Fintype.card (Pattern width)

theorem patterns_eq : patterns width = 2^width := by
  unfold patterns Pattern
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- At most half as many groups as selected sockets have a nonzero pattern. -/
theorem light_count (width : ℕ) (k j : ℕ) (hj : j ≤ k) :
    (light width k j).card ≤ (k * patterns width)^(j/2) := by
  classical
  let zero : Pattern width := fun _ => false
  let pat (s : Bank width k) (i : Fin k) : Pattern width := fun a => s (i,a)
  have zero_eq (s : Bank width k) (i : Fin k) (h : degree s i = 0) : pat s i = zero := by
    funext a
    change s (i,a) = false
    cases ha : s (i,a) with
    | false => rfl
    | true =>
      have pos : 0 < degree s i := card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
      omega
  have chooseS (s : ↥(light width k j)) : ∃ S : Finset (Fin k),
      S.card = j/2 ∧ ∀ i, pat s.val i ≠ zero → i ∈ S := by
    obtain ⟨den,w⟩ := (mem_filter.mp s.property).2
    let U := univ.filter fun i => pat s.val i ≠ zero
    have b : U.card * 2 ≤ j := calc
      _ = ∑ _i ∈ U, 2 := by simp
      _ ≤ ∑ i ∈ U, degree s.val i := by
        apply sum_le_sum
        intro i hi
        have e := den i
        have nz := mt (zero_eq _ _) (mem_filter.mp hi).2
        omega
      _ ≤ ∑ i, degree s.val i := sum_le_sum_of_subset (subset_univ _)
      _ = j := (weight_sum s.val).symm.trans w
    obtain ⟨S,hS,_,hc⟩ := exists_subsuperset_card_eq (subset_univ U) (n := j/2)
      (by omega) (by simp; omega)
    exact ⟨S,hc,fun i hi => hS (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
  choose S hc cover using chooseS
  let e (s : ↥(light width k j)) := (S s).equivFin.trans (finCongr (hc s))
  let code (s : ↥(light width k j)) (a : Fin (j/2)) : Fin k × Pattern width :=
    let i := ((e s).symm a).val
    (i, pat s.val i)
  have point (s t : ↥(light width k j)) (eq : code s = code t) (i : Fin k) (hi : pat s.val i ≠ zero) :
      pat s.val i = pat t.val i := by
    let u : ↥(S s) := ⟨i, cover s i hi⟩
    have h := congrFun eq (e s u)
    simp only [code, Equiv.symm_apply_apply, Prod.mk.injEq] at h
    exact h.2.trans (congrArg (pat t.val) h.1.symm)
  have inj : Function.Injective code := by
    intro s t eq
    apply Subtype.ext
    funext ⟨i,a⟩
    suffices pat s.val i = pat t.val i from congrFun this a
    by_cases h : pat s.val i = zero
    · by_cases g : pat t.val i = zero
      · exact h.trans g.symm
      exact (point t s eq.symm i g).symm
    exact point s t eq i h
  have h := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at h
  exact h

open scoped Classical in
def pieces (π : Pairing width k) (j : ℕ) :=
  ((light width k j) ×ˢ (light width k j)).filter fun a => agrees π a.1 a.2

def factor (width : ℕ) (j : ℕ) := patterns width^j * j.factorial
def amount (π : Pairing width k) (L : ℕ) := ∑ j ∈ range (L+1), (pieces π j).card
def scaleBound (width : ℕ) (L : ℕ) := ∑ j ∈ range (L+1), factor width j

theorem per_size (hw : 2 ≤ width) (hk : 0 < k) (hj : j ≤ k) :
    (∑ π : Pairing width k, (pieces π j).card) ≤ factor width j * Fintype.card (Pairing width k) := by
  let S := (light width k j) ×ˢ (light width k j)
  have sc : S.card ≤ (k * patterns width)^j := by
    unfold S
    rw [card_product]
    apply (Nat.mul_le_mul (light_count width k j hj) (light_count width k j hj)).trans
    rw [← pow_add]
    have hp : 0 < patterns width := Fintype.card_pos
    exact Nat.pow_le_pow_right (by positivity) (by omega)
  have each (a : Bank width k × Bank width k) (ha : a ∈ S) :
      (compatible a.1 a.2).card * k^j ≤ j.factorial * Fintype.card (Pairing width k) := by
    have w := (mem_filter.mp (mem_product.mp ha).2).2.2
    have h := matching a.1 a.2
    rw [w] at h
    have size := Nat.mul_le_mul_right k hw
    have d : k^j ≤ (width*k).descFactorial j :=
      (Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_sub_le_descFactorial _ _)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at d
    apply (Nat.mul_le_mul_left _ d).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ h
  have h := sum_le_sum each
  rw [← sum_mul, sum_const, smul_eq_mul] at h
  change (∑ π : Pairing width k, hits π S) ≤ _
  rw [count_hits]
  apply le_of_mul_le_mul_right _ (show 0 < k^j by positivity)
  exact h.trans ((Nat.mul_le_mul_right _ sc).trans_eq (by rw [mul_pow,factor]; ring))

theorem total_amount (hw : 2 ≤ width) (hk : 0 < k) {L : ℕ} (hl : L ≤ k) :
    (∑ π : Pairing width k, amount π L) ≤ scaleBound width L * Fintype.card (Pairing width k) := by
  unfold amount scaleBound
  rw [sum_comm, sum_mul]
  exact sum_le_sum fun j hj => per_size hw hk (by have := mem_range.mp hj; omega)

theorem thin_of_amount (hw : 2 ≤ width) {π : Pairing width k} (h : 2*B * amount π (2*width*B) ≤ k) : Thin π B := by
  classical
  intro P valid dis
  let s := P.filter (fun a => weight a.1 ≤ 2*width*B)
  let t := P.filter (fun a => ¬ weight a.1 ≤ 2*width*B)
  have split : s.card + t.card = P.card := card_filter_add_card_filter_not _
  have incl : s ⊆ (range (2*width*B+1)).biUnion (pieces π) := by
    intro a ha
    obtain ⟨p,b⟩ := mem_filter.mp ha
    obtain ⟨v,_,u,w⟩ := valid a p
    exact mem_biUnion.mpr ⟨weight a.1, mem_range.mpr (by omega), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,u,rfl⟩,
        mem_filter.mpr ⟨mem_univ _,w,(agrees_weight v).symm⟩⟩,v⟩⟩
  have small := (card_le_card incl).trans card_biUnion_le
  have hs := le_trans (Nat.mul_le_mul_left _ small) h
  have dt : (t : Set (Bank width k × Bank width k)).PairwiseDisjoint (fun a => support a.1) :=
    fun _ ha _ hb ne => dis (mem_filter.mp ha).1 (mem_filter.mp hb).1 ne
  have ht : t.card * (2*width*B) ≤ width*k := calc
    _ = ∑ _a ∈ t, 2*width*B := by simp
    _ ≤ ∑ a ∈ t, (support a.1).card := by
      apply sum_le_sum
      intro a ha
      exact (lt_of_not_ge (mem_filter.mp ha).2).le
    _ = (t.biUnion (fun a => support a.1)).card := (card_biUnion dt).symm
    _ ≤ width*k := (card_le_univ _).trans_eq (stub_card _ _)
  rw [← split, Nat.mul_add]
  have u : 2*B*t.card ≤ k := by
    apply le_of_mul_le_mul_left _ (show 0 < width by omega)
    convert ht using 1
    ring
  rw [mul_assoc] at hs u
  omega
end Dense.Draw
