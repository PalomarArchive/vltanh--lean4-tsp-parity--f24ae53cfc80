module
public import TSP.Parity.Poly
@[expose] public section
noncomputable section
open Finset
namespace Star
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

theorem lowW (x : ℝ) (hx : 0 < x) :
    16*W x (4/x^4) 1 = poly x lowP := by
  have ht : ∀ s, lowI s + 4*pos s = ones s + 4*split s ∧
      2 + pos s - split s + split s = 2 + pos s := by decide +kernel
  rw [W, Finset.mul_sum, ← lowCoeffs, collect _ _ _ _ lowRange]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨h1,h2⟩ := ht s
  have hx1 := congrArg (fun i : ℕ => x^i) h1
  have hx2 := congrArg (fun i : ℕ => (4:ℝ)^i) h2
  simp only [pow_add, pow_mul] at hx1 hx2
  simp only [term, lowC, Nat.cast_pow, Nat.cast_ofNat, one_pow, mul_one,
    one_div, inv_div, div_pow]
  field_simp
  have h := congrArg₂ (fun a b : ℝ => a*b) hx1 hx2
  nlinarith only [h]

theorem highW (x : ℝ) (hx : 0 < x) :
    32^3*x^3*W x (1/x^6) (1/(32*x^6)) = poly x highP := by
  have ht : ∀ s, highI s + 6*(pos s+opp s) = ones s + 3 ∧
      3 - split s - opp s + (split s+opp s) = 3 := by decide +kernel
  rw [W, Finset.mul_sum, ← highCoeffs, collect _ _ _ _ highRange]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨h1,h2⟩ := ht s
  have hx1 := congrArg (fun i : ℕ => x^i) h1
  have hx2 := congrArg (fun i : ℕ => (32:ℝ)^i) h2
  simp only [pow_add, pow_mul] at hx1 hx2
  have q : 1/(32*x^6)/(1/x^6) = 1/32 := by field_simp
  simp only [term, highC, Nat.cast_pow, Nat.cast_ofNat, q, div_pow, one_pow, mul_pow]
  field_simp
  have h := congrArg₂ (fun a b : ℝ => a*b) hx1 hx2
  nlinarith only [h]

theorem poly_low (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 3/5) :
    (poly x lowP)^2 ≤ 256 * ((1-x^2/32)*(1+x^2)^9) := by
  rcases hu.eq_or_lt with h|h
  · rw [h]; norm_num [lowP, poly]
  let y := 5*x/(3-5*x)
  have hy : 0 ≤ y := div_nonneg (by positivity) (by linarith)
  have eq : x = (3*y)/(5+5*y) := by
    have e : 0 < 3-5*x := by linarith
    apply (eq_div_iff (by positivity : (5:ℝ)+5*y ≠ 0)).mpr
    have h0 : y*(3-5*x) = 5*x := (div_mul_cancel₀ _ e.ne')
    nlinarith only [h0]
  rw [eq]
  simp only [poly, lowP, Nat.cast_ofNat, Nat.cast_zero]
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem poly_high (x : ℝ) (hx : (3:ℝ)/5 ≤ x) (hu : x ≤ 1) :
    (poly x highP)^2 ≤ 32^5 * ((1-x^2/32)*(1+x^2)^9) := by
  rcases hu.eq_or_lt with h|h
  · rw [h]; norm_num [highP, poly]
  let y := (5*x-3)/(5-5*x)
  have hy : 0 ≤ y := div_nonneg (by linarith) (by linarith)
  have eq : x = (3+5*y)/(5+5*y) := by
    have e : 0 < 5-5*x := by linarith
    apply (eq_div_iff (by positivity : (5:ℝ)+5*y ≠ 0)).mpr
    unfold y; field_simp; ring
  rw [eq]
  simp only [poly, highP, Nat.cast_ofNat]
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity
end Star
