module

public import TSP.Parity.EnvelopeTests

@[expose] public section
noncomputable section

namespace TSP.Mix
open Hom Block
set_option maxHeartbeats 1000000

variable {u v : ℝ} {r : Row}

private theorem low_ratio (hu : 0 ≤ u) (hv : 0 < v) (hd : 0 < r.den)
    (h : ℕ) (test : lowTest h r) :
    0 < value u v (base h r) ∧ ratio h r u v < 1 - point r u v ^ 2 / 5 := by
  simp only [lowTest, Bool.and_eq_true, beq_iff_eq] at test
  have e := value_lt hu hv _ _ test.2
  rw [value_plus _ _ _ _ test.1] at e
  simp only [value_scale, value_line, Nat.cast_ofNat] at e
  have h0 := value_nn hu hv.le (top h r)
  have h1 := value_nn hu hv.le (base h r)
  have hx : 0 < r.den*u + r.den*v := by positivity
  have pos : 0 < value u v (base h r) := by
    by_contra! bad
    rw [le_antisymm bad h1] at e
    simp only [mul_zero, add_zero] at e
    exact e.not_ge (by positivity)
  refine ⟨pos, ?_⟩
  unfold ratio point
  field_simp
  linarith only [e]

private theorem early (hu : 0 ≤ u) (hv : 0 < v) (hd : 0 < r.den)
    (t4 : lowTest 4 r) (t6 : lowTest 6 r) : Contracts r u v := by
  obtain ⟨p,h⟩ := low_ratio hu hv hd 4 t4
  obtain ⟨q,k⟩ := low_ratio hu hv hd 6 t6
  have hp : 0 ≤ ratio 4 r u v := div_nonneg (value_nn hu hv.le (top 4 r)) p.le
  have hq : 0 ≤ ratio 6 r u v := div_nonneg (value_nn hu hv.le (top 6 r)) q.le
  have a : ratio 4 r u v ≤ 1 := by linarith [sq_nonneg (point r u v)]
  have b : ratio 6 r u v ≤ 1 := by linarith [sq_nonneg (point r u v)]
  refine ⟨p, q, ?_⟩
  calc
    _ ≤ ratio 4 r u v * 1 :=
      mul_le_mul (pow_le_of_le_one hp a (by decide)) (pow_le_one₀ hq b) (by positivity) hp
    _ ≤ _ := by linarith [sq_nonneg (point r u v)]

private theorem amgm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 499*x+141*y ≤ 640) :
    x^499*y^141 ≤ 1 := by
  rcases hx.eq_or_lt with h0|hx
  · simp [← h0]
  rcases hy.eq_or_lt with h0|hy
  · simp [← h0]
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_one]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos hx, Real.log_le_sub_one_of_pos hy, h]

private theorem rounded {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 499*(100000*x/105333)+141*(100000*y/83204) ≤ 640) :
    x^499*y^141 ≤ 99999/100000 := by
  have t := amgm (by positivity) (by positivity) h
  have num : (100000:ℝ) * (105333^499 * 83204^141) ≤ 99999 * (100000^499 * 100000^141) := by
    exact_mod_cast (show 100000 * (105333^499 * 83204^141) ≤
      99999 * (100000^499 * 100000^141) from by decide +kernel)
  have finish : (105333^499 * (83204:ℝ)^141) / (100000^499 * 100000^141) ≤ 99999/100000 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by rw [mul_comm]; exact num)
  apply le_trans _ finish
  rw [div_pow, div_pow, mul_pow, mul_pow, div_mul_div_comm, mul_mul_mul_comm] at t
  rw [div_le_iff₀ (by positivity), one_mul] at t
  exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact t)

private theorem late (hu : 0 ≤ u) (hv : 0 < v) (test : highTest r)
    (hx : 0 ≤ point r u v) (hx' : point r u v ≤ 1) : Contracts r u v := by
  simp only [highTest, Bool.and_eq_true, beq_iff_eq] at test
  have e := value_lt hu hv _ _ test.2
  rw [value_scale, value_plus _ _ _ _ (by simp only [len_scale, test.1])] at e
  simp only [value_scale, value_mul, Nat.cast_mul, Nat.cast_ofNat] at e
  have p := value_nn hu hv.le (top 4 r)
  have q := value_nn hu hv.le (top 6 r)
  have a := value_nn hu hv.le (base 4 r)
  have b := value_nn hu hv.le (base 6 r)
  have pr : 0 < value u v (base 4 r) * value u v (base 6 r) :=
    pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) e) (by positivity)
  have ha := pos_of_mul_pos_left pr b
  have hb := pos_of_mul_pos_right pr a
  refine ⟨ha, hb, ?_⟩
  apply le_trans _ (show (99999:ℝ)/100000 ≤ 1 - point r u v^2/100000 by nlinarith)
  apply rounded (div_nonneg p ha.le) (div_nonneg q hb.le)
  field_simp
  linarith only [e]

private theorem point_le (hu : 0 ≤ u) (hv : 0 < v) (hd : 0 < r.den)
    (hl : r.lo ≤ r.den) (hh : r.hi ≤ r.den) : point r u v ≤ 1 :=
  (div_le_one (by positivity)).mpr
    (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hu)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hv.le))

/-- Real envelope bound. The normalized product loses at least
    x²/100000 on each interval, including its upper endpoint. -/
theorem contracts (hu : 0 ≤ u) (hv : 0 < v) :
    Contracts first u v ∧ Contracts middle u v ∧
    Contracts penultimate u v ∧ Contracts endpoint u v := by
  have H := early_tests
  have G := late_tests
  simp only [Bool.and_eq_true] at H G
  exact ⟨early hu hv (by decide) H.1.1.1 H.1.1.2, early hu hv (by decide) H.1.2 H.2,
    late hu hv G.1 (by unfold point; positivity) (point_le hu hv (by decide) (by decide) (by decide)),
    late hu hv G.2 (by unfold point; positivity) (point_le hu hv (by decide) (by decide) (by decide))⟩
end TSP.Mix
