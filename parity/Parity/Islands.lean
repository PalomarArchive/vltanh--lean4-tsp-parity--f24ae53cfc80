module
public import Parity.Formula

@[expose] public section
noncomputable section
namespace Star
open Finset
set_option maxHeartbeats 2000000
variable {k j B : ℕ}

/-- A nonempty group of matched edges with no star of degree one.
    No ordering, connectivity or evenness assumption is needed. -/
def Dense (s : Bank k) : Prop := ∀ i, ones (s i) ≠ 1
def Island (π : Pairing k) (a : Bank k × Bank k) : Prop :=
  agrees π a.1 a.2 ∧ 0 < weight a.1 ∧ Dense a.1 ∧ Dense a.2
def Thin (π : Pairing k) (B : ℕ) : Prop :=
  ∀ P : Finset (Bank k × Bank k), (∀ a ∈ P, Island π a) →
    (P : Set (Bank k × Bank k)).PairwiseDisjoint (fun a => support a.1) → B * P.card ≤ k

open scoped Classical in
def light (k j : ℕ) : Finset (Bank k) := univ.filter fun s => Dense s ∧ weight s = j

theorem light_count (k j : ℕ) (hj : j ≤ k) :
    (light k j).card ≤ (k*512)^(j/2) := by
  classical
  let zero : Bits := fun _ _ => false
  have zero_eq : ∀ u : Bits, ones u = 0 → u = zero := by
    have h : ∀ u : Bits, ones u = 0 → ∀ i j, u i j = false := by decide +kernel
    exact fun u hu => funext fun x => funext fun y => h u hu x y
  have chooseS (s : ↥(light k j)) : ∃ S : Finset (Fin k),
      S.card = j/2 ∧ ∀ i, s.val i ≠ zero → i ∈ S := by
    obtain ⟨den,w⟩ := (mem_filter.mp s.property).2
    let U := univ.filter fun i => s.val i ≠ zero
    have b : U.card * 2 ≤ j := calc
      _ = ∑ _i ∈ U, 2 := by simp
      _ ≤ ∑ i ∈ U, ones (s.val i) := by
        apply sum_le_sum
        intro i hi
        have e := den i
        have nz := mt (zero_eq _) (mem_filter.mp hi).2
        omega
      _ ≤ weight s.val := sum_le_sum_of_subset (subset_univ _)
      _ = j := w
    obtain ⟨S,hS,_,hc⟩ := exists_subsuperset_card_eq (subset_univ U) (n := j/2)
      (by omega) (by simp;omega)
    exact ⟨S,hc,fun i hi => hS (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
  choose S hc cover using chooseS
  let e (s : ↥(light k j)) := (S s).equivFin.trans (finCongr (hc s))
  let code (s : ↥(light k j)) (a : Fin (j/2)) : Fin k × Bits :=
    let i := ((e s).symm a).val
    (i,s.val i)
  have point (s t : ↥(light k j)) (eq : code s = code t) (i : Fin k) (hi : s.val i ≠ zero) :
      s.val i = t.val i := by
    let u : ↥(S s) := ⟨i,cover s i hi⟩
    have h := congrFun eq (e s u)
    simp only [code,Equiv.symm_apply_apply,Prod.mk.injEq] at h
    exact h.2.trans (congrArg t.val h.1.symm)
  have inj : Function.Injective code := by
    intro s t eq
    apply Subtype.ext; funext i
    by_cases a : s.val i = zero
    · by_cases b : t.val i = zero
      · exact a.trans b.symm
      exact (point t s eq.symm i b).symm
    exact point s t eq i a
  have h := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Bits,Triple,I,Fintype.card_bool] at h
  exact h

open scoped Classical in
def pieces (π : Pairing k) (j : ℕ) :=
  ((light k j) ×ˢ (light k j)).filter fun a => agrees π a.1 a.2
def factor (j : ℕ) := 512^j * j.factorial
def amount (π : Pairing k) (L : ℕ) := ∑ j ∈ range (L+1), (pieces π j).card
def scaleBound (L : ℕ) := ∑ j ∈ range (L+1), factor j

theorem per_size (hk : 0 < k) (hj : j ≤ k) :
    (∑ π : Pairing k, (pieces π j).card) ≤ factor j * Fintype.card (Pairing k) := by
  classical
  let S := (light k j) ×ˢ (light k j)
  have sc : S.card ≤ (k*512)^j := by
    unfold S; rw [card_product]
    apply (Nat.mul_le_mul (light_count k j hj) (light_count k j hj)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by positivity) (by omega)
  have each (a : Bank k × Bank k) (ha : a ∈ S) :
      (compatible a.1 a.2).card * k^j ≤ j.factorial * Fintype.card (Pairing k) := by
    have w := (mem_filter.mp (mem_product.mp ha).2).2.2
    have h := matching a.1 a.2
    rw [w] at h
    have d : k^j ≤ (9*k).descFactorial j :=
      (Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_sub_le_descFactorial _ _)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at d
    apply (Nat.mul_le_mul_left _ d).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ h
  have h := sum_le_sum each
  rw [← sum_mul,sum_const,smul_eq_mul] at h
  have sw : (∑ π : Pairing k, (pieces π j).card) = ∑ a ∈ S, (compatible a.1 a.2).card := by
    have H := sum_comm (s := (univ : Finset (Pairing k))) (t := S)
      (f := fun π a => if agrees π a.1 a.2 then (1:ℕ) else 0)
    simpa only [sum_boole,Nat.cast_id,pieces,compatible,S] using H
  rw [sw]
  apply le_of_mul_le_mul_right _ (show 0 < k^j by positivity)
  exact h.trans ((Nat.mul_le_mul_right _ sc).trans_eq (by rw [mul_pow,factor];ring))

theorem total_amount (hk : 0 < k) {L : ℕ} (hl : L ≤ k) :
    (∑ π : Pairing k, amount π L) ≤ scaleBound L * Fintype.card (Pairing k) := by
  unfold amount scaleBound
  rw [sum_comm,sum_mul]
  exact sum_le_sum fun j hj => per_size hk (by have := mem_range.mp hj; omega)

theorem thin_of_amount {π : Pairing k} (h : 2*B * amount π (18*B) ≤ k) : Thin π B := by
  classical
  intro P valid dis
  let s := P.filter (fun a => weight a.1 ≤ 18*B)
  let t := P.filter (fun a => ¬ weight a.1 ≤ 18*B)
  have split : s.card + t.card = P.card := card_filter_add_card_filter_not _
  have incl : s ⊆ (range (18*B+1)).biUnion (pieces π) := by
    intro a ha
    obtain ⟨p,b⟩ := mem_filter.mp ha
    obtain ⟨v,_,u,w⟩ := valid a p
    exact mem_biUnion.mpr ⟨weight a.1,mem_range.mpr (by omega),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,u,rfl⟩,
        mem_filter.mpr ⟨mem_univ _,w,(agrees_weight v).symm⟩⟩,v⟩⟩
  have small := (card_le_card incl).trans card_biUnion_le
  have hs := le_trans (Nat.mul_le_mul_left _ small) h
  have dt : (t : Set (Bank k × Bank k)).PairwiseDisjoint (fun a => support a.1) :=
    fun _ ha _ hb ne => dis (mem_filter.mp ha).1 (mem_filter.mp hb).1 ne
  have ht : t.card * (18*B) ≤ 9*k := calc
    _ = ∑ _a ∈ t, 18*B := by simp
    _ ≤ ∑ a ∈ t, (support a.1).card := by
      apply sum_le_sum; intro a ha
      have := (mem_filter.mp ha).2
      rw [card_support];omega
    _ = (t.biUnion (fun a => support a.1)).card := (card_biUnion dt).symm
    _ ≤ 9*k := (card_le_univ _).trans_eq (stub_card _)
  rw [← split, Nat.mul_add]
  rw [Nat.mul_comm t.card, mul_assoc] at ht
  rw [mul_assoc] at hs
  omega

theorem rich_pairing (hk : 0 < k) (hl : 18*B ≤ k)
    (big : 8*budget + 2*(B:ℝ)*(C (18*B) + scaleBound (18*B)) < k) :
    ∃ π : Pairing k, Good π ∧ Connected π ∧ Sparse π B ∧ Thin π B := by
  let w : ℝ := 2*(B:ℝ)/k
  have wn : 0 ≤ w := by unfold w; positivity
  have cnt : (∑ π : Pairing k, ((brief π (18*B) + amount π (18*B)):ℝ)) ≤ ((C (18*B) + scaleBound (18*B)):ℝ) * mass k := by
    unfold mass
    have ab := Nat.add_le_add (count_brief hk hl) (total_amount hk hl)
    rw [← add_mul,← sum_add_distrib] at ab
    exact_mod_cast ab
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have h : (∑ π : Pairing k, (failures π + w * (brief π (18*B) + amount π (18*B)))) <
      ∑ _π : Pairing k, (1:ℝ) := by
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
    apply lt_of_le_of_lt (add_le_add (all_classes hk) (mul_le_mul_of_nonneg_left cnt wn))
    change _ < mass k
    unfold w
    have mp := mass_pos k
    field_simp
    nlinarith [mul_lt_mul_of_pos_left big mp]
  obtain ⟨π,_,hπ⟩ := exists_lt_of_sum_lt h
  have good : Good π := good_of_small (by
    have : 0 ≤ w * ((brief π (18*B) + amount π (18*B)):ℝ) := by positivity
    linarith)

  have bound : w * ((brief π (18*B) + amount π (18*B)):ℝ) ≤ 1 := by linarith [failures_nn π]
  unfold w at bound
  rw [div_mul_eq_mul_div, div_le_iff₀ kp, one_mul] at bound
  have z : 2*B * (brief π (18*B) + amount π (18*B)) ≤ k := by exact_mod_cast bound
  rw [mul_add] at z
  exact ⟨π,good,connected good,sparse_of_brief (by omega),thin_of_amount (by omega)⟩

theorem rich (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∃ π : Pairing k,
    Good π ∧ Connected π ∧ Sparse π B ∧ Thin π B := by
  obtain ⟨K,hK⟩ := exists_nat_gt (8*budget + 2*(B:ℝ)*(C (18*B) + scaleBound (18*B)))
  refine ⟨K+18*B+1,fun k hk => rich_pairing (by omega) (by omega) ?_⟩
  exact hK.trans_le (by exact_mod_cast (show K ≤ k by omega))
theorem signed_rich (B : ℕ) : ∃ K : ℕ, ∀ l ≥ K, ∃ T : Template (2*l),
    Good T.π ∧ Connected T.π ∧ Sparse T.π B ∧ Thin T.π B := by
  obtain ⟨K,h⟩ := rich B
  refine ⟨K,fun l hl => ?_⟩
  obtain ⟨π,hπ,hc,hs⟩ := h (2*l) (by omega)
  obtain ⟨a,b,hab,ba,bb⟩ := sign π
  let s : Label (2*l) := fun i => if i then a else b
  have bal : ∀ i, Balanced (s i) := by intro i; cases i; exact bb; exact ba
  obtain ⟨r,hr⟩ := assign_slots s bal
  exact ⟨⟨π,s,r,hab,bal,hr⟩,hπ,hc,hs⟩

end Star
