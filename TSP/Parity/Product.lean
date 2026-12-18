module
public import TSP.Parity.Weights
public import TSP.Parity.Bridge

@[expose] public section
noncomputable section
namespace TSP.Mix
open Barrier

theorem count_nonneg {x z v : ℝ} (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v)
    (h : ℕ) (p : List Profile) : 0 ≤ count h x z v p := by
  have vv : 0 < v := by linarith
  have mx (l : List MD) : 0 ≤ maximum z v l := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih => exact ih.trans (le_max_right _ _)
  induction p with
  | nil => exact le_rfl
  | cons p l ih =>
    rw [count, List.foldr_cons]
    exact add_nonneg (mul_nonneg (by positivity) (mx _)) ih

/-- **Joint decay** (`thm:dense`). The weights can be chosen at every real cut. -/
theorem decay {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ z v : ℝ, 0 < z ∧ 1 ≤ v ∧ z*v ≤ 1 ∧ z ≤ x^2 ∧
      R x 4 z v ^ 499 * R x 6 z v ^ 141 ≤ 1 - x^2/100000 := by
  obtain ⟨r,u,w,hr,hu,hw,hd,e,c,hv,hb,hz,hs⟩ := select_row hx hx1
  let v := r.a / x ^ r.k
  let b := r.num / (r.c * x ^ r.i)
  let z := b / v
  have vp : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have asc (h : ℕ) (hh : h = 4 ∨ h = 6) (d : 0 < value u w (base h r)) :
      R x h z v ≤ ratio h r u w := by
    have t := bridge hr hh hu hw hd d
    dsimp only at t
    rw [e] at t
    exact t
  have nn (h : ℕ) : 0 ≤ R x h z v :=
    div_nonneg (count_nonneg hx hz hv h _) (by positivity)
  refine ⟨z,v,hz,hv,?_,hs,?_⟩
  · rw [show z = b/v from rfl, div_mul_cancel₀ _ vp.ne']
    exact hb
  have a := asc 4 (.inl rfl) c.1
  have d := asc 6 (.inr rfl) c.2.1
  have g := c.2.2
  rw [e] at g
  exact le_trans (mul_le_mul (pow_le_pow_left₀ (nn 4) a 499)
    (pow_le_pow_left₀ (nn 6) d 141) (pow_nonneg (nn 6) _) (pow_nonneg ((nn 4).trans a) _)) g

theorem partition_bound {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ z v : ℝ, 0 < z ∧ 1 ≤ v ∧ z*v ≤ 1 ∧ z ≤ x^2 ∧
      count 4 x z v (enumerate 4) ^ 499 * count 6 x z v (enumerate 6) ^ 141 ≤
      (1-x^2/100000) * ((1+x^2)^8526 * (z*v)^1421) := by
  obtain ⟨z,v,hz,hv,hb,hs,h⟩ := decay hx hx1
  have : 0 < v := lt_of_lt_of_le zero_lt_one hv
  refine ⟨z,v,hz,hv,hb,hs,?_⟩
  rw [R, R, div_pow, div_pow, div_mul_div_comm, mul_pow _ _ 499, mul_pow _ _ 141,
    mul_mul_mul_comm (((1+x^2)^(3*4))^499) _ (((1+x^2)^(3*6))^141) _] at h
  simp only [← pow_mul, ← pow_add] at h
  exact (div_le_iff₀ (by positivity)).mp h
end TSP.Mix
