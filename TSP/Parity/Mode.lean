module
public import TSP.Parity.Base

@[expose] public section
noncomputable section
open Finset
namespace Star

/-- A binomial mode bound with a linear factor. The fourth-order witness
    penalty absorbs the loss, so no asymptotic factorial estimates are used. -/
theorem mode_bound {n j : ℕ} (_hj : 0 < j) (hn : j < n) {r : ℝ}
    (hr : 0 < r) (he : r * (n-j : ℝ) = j) :
    (1+r)^n ≤ ((n:ℝ)+1)*(r^j * (n.choose j : ℝ)) := by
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
  have u := sum_le_card_nsmul _ _ _ peak
  rw [add_comm (1:ℝ), add_pow]
  simpa [f, nsmul_eq_mul] using u

def rho := Real.exp (-(1:ℝ)/288)
theorem decay {j k : ℕ} {x : ℝ} (h : (j:ℝ) ≤ 9*k*x^2) (hx : x ≤ 1) (hp : 0 < x) :
    (1-x^2/32)^k ≤ rho^j := by
  have step : 1-x^2/32 ≤ Real.exp (-x^2/32) := by
    linarith [Real.add_one_le_exp (-x^2/32)]
  have h0 : 0 ≤ 1-x^2/32 := by nlinarith
  apply le_trans (pow_le_pow_left₀ h0 step k)
  unfold rho
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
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
end Star
