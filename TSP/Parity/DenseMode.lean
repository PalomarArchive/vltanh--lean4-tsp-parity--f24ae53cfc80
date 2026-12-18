module
public import TSP.Parity.Base

@[expose] public section
noncomputable section
open Finset
namespace Dense

/-- Above twice the mode each successive term is at most half the preceding one.
    This keeps the binomial loss independent of the bank size. -/
theorem mode_bound {n j : ℕ} (hj : 2*j ≤ n) (hn : j < n) {r : ℝ}
    (hr : 0 < r) (he : r * (n-j : ℝ) = j) :
    (1+r)^n ≤ (2*(j:ℝ)+2)*(r^j * (n.choose j : ℝ)) := by
  let f (i : ℕ) : ℝ := r^i * (n.choose i : ℝ)
  have eq (i : ℕ) (hi : i < n) :
      f (i+1) * (i+1 : ℝ) = f i * (r * (n-i : ℝ)) := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n i)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub hi.le] at h
    dsimp [f]
    rw [pow_succ, mul_assoc, mul_assoc, mul_assoc, h]
    ring
  have rise (i : ℕ) (hi : i < j) : f i ≤ f (i+1) := by
    have a : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
    have b : (i:ℝ) ≤ j := by linarith
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < i + 1 by positivity)
    rw [eq i (lt_trans hi hn)]
    apply mul_le_mul_of_nonneg_left _ (by unfold f; positivity)
    nlinarith
  have fall (i : ℕ) (h : j ≤ i) (hi : i < n) : f (i+1) ≤ f i := by
    have a : (j:ℝ) ≤ i := by exact_mod_cast h
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < i + 1 by positivity)
    rw [eq i hi]
    apply mul_le_mul_of_nonneg_left _ (by unfold f; positivity)
    nlinarith
  have peak (i : ℕ) (hi : i ∈ range (n+1)) : f i ≤ f j := by
    rcases le_total i j with h|h
    · exact Nat.decreasingInduction (motive := fun a _ => f a ≤ f j)
        (fun a ha ih => le_trans (rise a ha) ih) (le_refl _) h
    · have ii : i ≤ n := by simpa using hi
      exact Nat.le_induction (motive := fun a _ => a ≤ n → f a ≤ f j)
        (fun _ => le_refl _) (fun a ha ih hle =>
          le_trans (fall a ha hle) (ih (by omega))) i h ii
  have half (i : ℕ) (h : 2*j ≤ i) (hi : i < n) : 2*f (i+1) ≤ f i := by
    have a : 2*(j:ℝ) ≤ i := by exact_mod_cast h
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < i + 1 by positivity)
    rw [mul_assoc, eq i hi, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by unfold f; positivity)
    have b : (j:ℝ) ≤ i := by linarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith
  have partial_sum (m : ℕ) (hm : 2*j ≤ m) (hu : m ≤ n) :
      (∑ i ∈ range (m+1), f i) + f m ≤ (2*(j:ℝ)+2)*f j := by
    induction m, hm using Nat.le_induction with
    | base =>
      have a := sum_le_card_nsmul (range (2*j+1)) f (f j) (fun i hi =>
        peak i (mem_range.mpr (by have := mem_range.mp hi; omega)))
      rw [card_range, nsmul_eq_mul] at a
      push_cast at a
      linarith [peak (2*j) (mem_range.mpr (by omega))]
    | succ i hi ih =>
      rw [sum_range_succ]
      linarith [ih (by omega), half i hi hu]
  have u := le_trans (le_add_of_nonneg_right (show 0 ≤ f n by unfold f; positivity))
    (partial_sum n hj le_rfl)
  rw [add_comm (1:ℝ), add_pow]
  simpa [f] using u

def rho := Real.exp (-(1:ℝ)/852600000)

theorem decay {j k : ℕ} {x : ℝ} (h : (j:ℝ) ≤ 17052*k*x^2) (hx : x ≤ 1) (hp : 0 < x) :
    ((1-x^2/100000)^2)^k ≤ rho^j := by
  have step : 1-x^2/100000 ≤ Real.exp (-x^2/100000) := by
    linarith [Real.add_one_le_exp (-x^2/100000)]
  have h0 : 0 ≤ 1-x^2/100000 := by nlinarith
  rw [← pow_mul]
  apply le_trans (pow_le_pow_left₀ h0 step _)
  unfold rho
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  linarith

def budget := ∑' j : ℕ, (j:ℝ)^2 * rho^j

theorem geometric (u : Finset ℕ) :
    ∑ j ∈ u, (j:ℝ)^2 * rho^j ≤ budget := by
  have h : ‖rho‖ < 1 := by
    unfold rho
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    norm_num
  exact (summable_pow_mul_geometric_of_norm_lt_one 2 h).sum_le_tsum u
    (fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg (Real.exp_pos _).le _))
end Dense
