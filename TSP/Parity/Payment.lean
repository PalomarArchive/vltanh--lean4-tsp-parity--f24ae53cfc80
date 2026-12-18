module
public import TSP.Parity.Groups
public import TSP.Parity.Boundary
public import TSP.Parity.Product

@[expose] public section
noncomputable section
open Finset
namespace Dense
variable {k j : ℕ} {x z v : ℝ}

theorem price_nn (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v) (s : Bank k) :
    0 ≤ price x z v s :=
  prod_nonneg fun _ _ => Block.value_nn hx hz hv _

theorem price_le (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v) (s : Bank k) (e : Masks k) :
    x^weight s * z^mixed s e * v^ports s e ≤ price x z v s := by
  have vp : 0 < v := lt_of_lt_of_le zero_lt_one hv
  rw [weight_blocks, mixed, ports, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum,
    ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => by positivity) (fun i _ => Block.pay hx hz hv (unpack k s i) (e i).property)

private theorem pay {a b l : ℕ} (hz : 0 < z) (hv : 1 ≤ v) (hb : z*v ≤ 1)
    (h : a < b) (t : a < l) : (z*v)^l ≤ z * (z^a * v^b) := by
  have vp : 0 < v := lt_of_lt_of_le zero_lt_one hv
  apply le_trans (pow_le_pow_of_le_one (by positivity) hb t)
  rw [mul_pow, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv h)
    (by positivity)) hz.le

theorem payment (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v) (hb : z*v ≤ 1)
    {s t : Bank k} (p : bad s t) (hs : weight s = j) (ht : weight t = j) :
    (x^2)^j * (z*v)^(2842*k) ≤ z * (price x z v s * price x z v t) := by
  obtain ⟨e,f,ha,hl⟩ := p
  have h := pay hz hv hb ha hl
  have vv : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have h1 := price_le hx hz hv s e
  have h2 := price_le hx hz hv t f
  rw [hs] at h1
  rw [ht] at h2
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (x^2)^j)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity)
    (price_nn hx hz hv s)) hz.le)
  rw [pow_add, pow_add, ← pow_mul, mul_comm 2, pow_mul, sq]
  exact le_of_eq (by ac_rfl)

theorem weighted_count (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v) (hb : z*v ≤ 1)
    (k j : ℕ) : ((classSet (k:=k) bad j).card:ℝ) * (x^2)^j * (z*v)^(2842*k) ≤
    z * ((W x z v 4 ^ 499 * W x z v 6 ^ 141)^k)^2 := by
  classical
  let f : Bank k × Bank k → ℝ := fun a => z * (price x z v a.1 * price x z v a.2)
  have nn (a : Bank k × Bank k) : 0 ≤ f a :=
    mul_nonneg hz.le (mul_nonneg (price_nn hx hz hv _) (price_nn hx hz hv _))
  have each (a : Bank k × Bank k) (ha : a ∈ classSet bad j) :
      (x^2)^j * (z*v)^(2842*k) ≤ f a := by
    obtain ⟨_,hs,ht,p⟩ := mem_filter.mp ha
    exact payment hx hz hv hb p hs ht
  have e := (sum_le_sum each).trans (sum_le_univ_sum_of_nonneg nn)
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, Fintype.sum_prod_type] at e
  apply e.trans_eq
  unfold f
  simp_rw [← mul_sum]
  rw [← sum_mul,price_sum,sq]

end Dense
