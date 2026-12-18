module
public import TSP.Parity.Bank

@[expose] public section
noncomputable section
open Finset
namespace Star
variable {k j : ℕ}

theorem mass_pos (k : ℕ) : 0 < mass k := by
  unfold mass
  exact_mod_cast Fintype.card_pos

theorem loss_nn (π : Pairing k) (j : ℕ) : 0 ≤ loss π j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

private theorem loss_rate {x v b : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hv : 1 ≤ v) (hb : 0 < b) (hu : b ≤ 1)
    (hj : 0 < j) (hn : j < 9*k)
    (eq : x^2 * (↑(9*k : ℕ) - j : ℝ) = j)
    (rate : W x v b ^ 2 ≤ b*((1-x^2/32)*(1+x^2)^9)) :
    (∑ π : Pairing k, loss π j) ≤
      mass k * (b/v * (↑(9*k : ℕ)+1)) * rho^j := by
  have hpos : 0 < v := by linarith
  have mm := mass_pos k
  have hmode := mode_bound hj hn (by positivity : 0 < x^2) eq
  have hscale : (j:ℝ) ≤ 9*k*x^2 := by
    push_cast at eq; nlinarith [mul_nonneg (sq_nonneg x) (Nat.cast_nonneg (α := ℝ) j)]
  have hdec := decay hscale hx1 hx
  have rate' := pow_le_pow_left₀ (sq_nonneg _) rate k
  rw [mul_pow, mul_pow (1-x^2/32), ← pow_mul (1+x^2)] at rate'
  have hchoose : 0 < ((9*k).choose j : ℝ) := by exact_mod_cast Nat.choose_pos hn.le
  apply le_of_mul_le_mul_right _ (show 0 < ((9*k).choose j : ℝ) * (x^2)^j * b^k by positivity)
  apply le_trans (weighted j hx hv hb hu)
  have hh := mul_le_mul_of_nonneg_left rate' (show 0 ≤ mass k * (b/v) by positivity)
  apply le_trans hh
  have hprod := mul_le_mul hdec hmode (by positivity) (by unfold rho; positivity)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod
    (pow_nonneg hb.le k)) (show 0 ≤ mass k * (b/v) by positivity))
  exact le_of_eq (by ring)

theorem class_bound (hk : 0 < k) (hj : 0 < j) (hu : 2*j ≤ 9*k) :
    (∑ π : Pairing k, loss π j) ≤
      mass k * (8/k) * ((j:ℝ)^2 * rho^j) := by
  let n : ℝ := ↑(9*k : ℕ)
  have hn : n = 9*k := by unfold n; push_cast; rfl
  have jk : 2*(j:ℝ) ≤ n := by unfold n; exact_mod_cast hu
  have jp : (0:ℝ) < j := by exact_mod_cast hj
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have dn : 0 < n-j := by linarith
  let x := Real.sqrt ((j:ℝ)/(n-j))
  have hx : 0 < x := Real.sqrt_pos.2 (by positivity)
  have hx1 : x ≤ 1 := Real.sqrt_le_one.2 ((div_le_one dn).mpr (by linarith))
  have eq : x^2 * (n-j) = (j:ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ dn.ne'
  obtain ⟨v,b,hv,hb,hb1,hz,rate⟩ := weights x hx hx1
  have x2 : x^2 ≤ (j:ℝ)/(4*k) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ n-j-4*k by linarith)]
  have aux : (b/v) * (n+1) ≤ 8/k * (j:ℝ)^2 := by
    apply le_trans (mul_le_mul_of_nonneg_right hz (by linarith : 0 ≤ n+1))
    rw [show x^4 = (x^2)^2 from (pow_mul x 2 2)]
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) x2 2)
      (by linarith : 0 ≤ n+1))
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (j:ℝ)) (show 0 ≤ 128*k - (n+1) by linarith)]
  apply le_trans (loss_rate hx hx1 hv hb hb1 hj (by omega) eq rate)
  rw [mul_assoc (mass k), mul_assoc (mass k)]
  apply mul_le_mul_of_nonneg_left _ (mass_pos _).le
  rw [← mul_assoc (8/(k:ℝ))]
  exact mul_le_mul_of_nonneg_right aux (by unfold rho; positivity)

def classes (k : ℕ) := Icc 1 (9*k/2)
def failures (π : Pairing k) := ∑ j ∈ classes k, loss π j

theorem all_classes (hk : 0 < k) :
    (∑ π : Pairing k, failures π) ≤ mass k * (8/k) * budget := by
  unfold failures
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := classes k) (g := fun j : ℕ => mass k * (8/k) * ((j:ℝ)^2 * rho^j))
    (fun j hj => class_bound hk (mem_Icc.mp hj).1 (by
      have := (mem_Icc.mp hj).2; omega)))
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (geometric _) (by have := mass_pos k; positivity)

end Star
