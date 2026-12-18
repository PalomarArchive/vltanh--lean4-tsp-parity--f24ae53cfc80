module
public import TSP.Parity.Rate
public import TSP.Parity.Mode
public import TSP.Parity.Count

@[expose] public section
noncomputable section
open Finset
namespace Star
set_option maxHeartbeats 2000000

theorem weights (x : ℝ) (hx : 0 < x) (hu : x ≤ 1) :
    ∃ v b : ℝ, 1 ≤ v ∧ 0 < b ∧ b ≤ 1 ∧ b/v ≤ x^4 ∧
      (W x v b)^2 ≤ b * ((1-x^2/32)*(1+x^2)^9) := by
  rcases le_total x (3/5) with hl|hl
  · have a := pow_le_one₀ hx.le hu (n := 4)
    refine ⟨4/x^4,1,(le_div_iff₀ (by positivity)).mpr (by linarith),
      by norm_num,le_rfl,?_,?_⟩
    · rw [one_div, inv_div]; linarith [pow_pos hx 4]
    · have h := poly_low x hx.le hl
      rw [← lowW x hx] at h
      linarith
  · have a := pow_le_one₀ hx.le hu (n := 6)
    have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/5) hl 6
    refine ⟨1/x^6,1/(32*x^6), (le_div_iff₀ (by positivity)).mpr (by linarith),
      by positivity, (div_le_iff₀ (by positivity)).mpr (by norm_num at h6; linarith),?_,?_⟩
    · rw [show (1:ℝ)/(32*x^6)/(1/x^6) = 1/32 by field_simp]
      have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/5) hl 4
      norm_num at h4; linarith
    · have h := poly_high x hl hu
      rw [← highW x hx] at h
      field_simp
      rw [mul_comm (x^6) 32]
      linarith

def value {k : ℕ} (x v b : ℝ) (s : Bank k) := ∏ i, term x v b (s i)

theorem partition (x v b : ℝ) (k : ℕ) :
    (∑ s : Bank k, ∑ t : Bank k, value x v b s * value x v b t) = (W x v b ^ 2)^k := by
  have eq : (∑ s : Bank k, value x v b s) = W x v b ^ k := by
    simpa [value, W] using
      (Fintype.prod_sum (κ := fun _ : Fin k => Bits)
        (fun _ s => term x v b s)).symm
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, eq, ← sq, ← pow_mul, Nat.mul_comm, pow_mul]

variable {k j : ℕ} {x v b : ℝ}

theorem value_nn (hx : 0 < x) (hv : 1 ≤ v) (hb : 0 < b) (s : Bank k) :
    0 ≤ value x v b s := by
  have : 0 < v := by linarith
  exact prod_nonneg fun _ _ => by unfold term; positivity

theorem value_eq (s : Bank k) :
    value x v b s = x^weight s * v^(∑ i, pos (s i)) *
      (b/v)^(∑ i, split (s i)) * b^(∑ i, opp (s i)) := by
  simp only [value, term, weight, prod_mul_distrib, prod_pow_eq_pow_sum]

private theorem pay {a t c : ℕ} (hv : 1 ≤ v) (hb : 0 < b) (hu : b ≤ 1)
    (h1 : t < a) (h2 : t+c < k) :
    b^k ≤ b/v * (v^a * (b/v)^t * b^c) := by
  have vp : 0 < v := by linarith
  calc
    b^k ≤ b^(t+c+1) := pow_le_pow_of_le_one hb.le hu h2
    _ = b/v * (v^(t+1) * (b/v)^t * b^c) := by
      rw [pow_succ, pow_add, pow_succ, div_pow]
      field_simp
    _ ≤ _ := by
      have h := pow_le_pow_right₀ hv h1
      rw [show t.succ = t+1 from rfl] at h
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)) (by positivity)

theorem charge {s t : Bank k} (hx : 0 < x) (hv : 1 ≤ v) (hb : 0 < b) (hu : b ≤ 1)
    (h : excess s t) (hs : weight s = j) (ht : weight t = j) :
    (x^2)^j * b^k ≤ b/v * (value x v b s * value x v b t) := by
  have e := pay (k := k) (a := (∑ i, pos (s i)) + ∑ i, pos (t i))
    (t := (∑ i, split (s i)) + ∑ i, split (t i))
    (c := (∑ i, opp (s i)) + ∑ i, opp (t i)) hv hb hu h.1 (by
      unfold excess at h; omega)
  rw [pow_add, pow_add, pow_add] at e
  apply le_trans (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (x^2)^j))
  rw [value_eq, value_eq, hs, ht, ← pow_mul, Nat.mul_comm 2, pow_mul, sq]
  exact le_of_eq (by ac_rfl)

open scoped Classical in
def loss (π : Pairing k) (j : ℕ) : ℝ :=
  ∑ s : Bank k, ∑ t : Bank k,
    if agrees π s t ∧ weight s = j ∧ excess s t then (1:ℝ) else 0

def mass (k : ℕ) : ℝ := Fintype.card (Pairing k)

theorem weighted (j : ℕ) (hx : 0 < x) (hv : 1 ≤ v) (hb : 0 < b) (hu : b ≤ 1) :
    (∑ π : Pairing k, loss π j) * ((9*k).choose j * (x^2)^j * b^k) ≤
       mass k * (b/v) * (W x v b ^ 2)^k := by
  classical
  let f (s t : Bank k) (π : Pairing k) : ℝ :=
    if agrees π s t ∧ weight s = j ∧ excess s t then 1 else 0
  have swap : (∑ π : Pairing k, loss π j) =
      ∑ s : Bank k, ∑ t : Bank k, ∑ π, f s t π := by
    unfold loss
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [swap, ← partition]
  simp only [sum_mul, mul_sum]
  apply sum_le_sum; intro s _
  apply sum_le_sum; intro t _
  rw [← sum_mul]
  have mm : 0 ≤ mass k := Nat.cast_nonneg _
  have vp : 0 < v := by linarith
  have nn := mul_nonneg (mul_nonneg mm (div_nonneg hb.le vp.le))
    (mul_nonneg (value_nn hx hv hb s) (value_nn hx hv hb t))
  by_cases hh : weight s = j ∧ weight t = j ∧ excess s t
  · obtain ⟨hs,ht,h⟩ := hh
    have sumf : (∑ π, f s t π) = ((compatible s t).card : ℝ) := by
      simp [f, hs, h, sum_boole, compatible]
    have hm : ((compatible s t).card : ℝ) * ((9*k).choose j : ℝ) ≤ mass k := by
      rw [← ht]
      unfold mass
      exact_mod_cast matching s t
    rw [sumf, ← mul_assoc, ← mul_assoc, mul_assoc _ ((x^2)^j), mul_assoc (mass k)]
    exact mul_le_mul hm (charge hx hv hb hu h hs ht) (by positivity) mm
  · have zero (π : Pairing k) : f s t π = 0 := by
      simp only [f, ite_eq_right_iff]
      rintro ⟨ha,hs,hb⟩
      exact (hh ⟨hs,(agrees_weight ha).symm.trans hs,hb⟩).elim
    simpa only [zero, sum_const_zero, zero_mul] using nn
end Star
