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

namespace Draw
private theorem pay {a b l : ℕ} (hz : 0 < z) (hv : 1 ≤ v) (hb : z*v ≤ 1)
    (h : a < b) (t : a < l) : (z*v)^l ≤ z * (z^a * v^b) := by
  have vp : 0 < v := lt_of_lt_of_le zero_lt_one hv
  apply le_trans (pow_le_pow_of_le_one (by positivity) hb t)
  rw [mul_pow, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv h)
    (by positivity)) hz.le

theorem pair_cost {a b c d j l : ℕ} {u w : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v) (hb : z*v ≤ 1)
    (ha : a + b < c + d) (hl : a+b < l)
    (h1 : x^j * z^a * v^c ≤ u) (h2 : x^j * z^b * v^d ≤ w) :
    (x^2)^j * (z*v)^l ≤ z * (u * w) := by
  have h := pay hz hv hb ha hl
  have vv : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have nn : 0 ≤ u := le_trans (by positivity) h1
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (x^2)^j)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) nn) hz.le)
  rw [pow_add, pow_add, ← pow_mul, mul_comm 2, pow_mul, sq]
  exact le_of_eq (by ac_rfl)

theorem weighted_count {width l : ℕ} {bad : Bank width k → Bank width k → Prop}
    (f : Bank width k → ℝ) (nn : ∀ s, 0 ≤ f s) (hz : 0 < z)
    (pay : ∀ s t, bad s t → weight s = j → weight t = j →
      (x^2)^j * (z*v)^l ≤ z*(f s * f t)) :
    ((classSet bad j).card:ℝ) * (x^2)^j * (z*v)^l ≤ z * (∑ s, f s)^2 := by
  classical
  let g : Bank width k × Bank width k → ℝ := fun a => z * (f a.1 * f a.2)
  have pos (a : Bank width k × Bank width k) : 0 ≤ g a :=
    mul_nonneg hz.le (mul_nonneg (nn _) (nn _))
  have each (a : Bank width k × Bank width k) (ha : a ∈ classSet bad j) :
      (x^2)^j * (z*v)^l ≤ g a := by
    obtain ⟨_,hs,ht,p⟩ := mem_filter.mp ha
    exact pay _ _ p hs ht
  have e := (sum_le_sum each).trans (sum_le_univ_sum_of_nonneg pos)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,Fintype.sum_prod_type] at e
  apply e.trans_eq
  unfold g
  simp_rw [← mul_sum]
  rw [← sum_mul,sq]

open Filter Topology in
theorem rate_of_bound {width : ℕ} {bad : Bank width k → Bank width k → Prop}
    (estimate : ∀ (j : ℕ) {x : ℝ}, 0 < x → x ≤ 1 →
      (classSet bad j).card * (x^2)^j ≤ x^2 * ((1-x^2/100000)^2 * (1+x^2)^width)^k) :
    Rate bad := by
  refine ⟨?_, fun j _ _ _ hx hx1 _ => estimate j hx hx1⟩
  let f (x : ℝ) := x^2 * ((1-x^2/100000)^2 * (1+x^2)^width)^k
  have cont : Continuous f := by unfold f; fun_prop
  have lim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using (cont.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
  have h : ((classSet (k:=k) bad 0).card:ℝ) ≤ 0 := by
    apply ge_of_tendsto lim
    exact (show ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one).mono
      fun x hx => by simpa [f] using estimate 0 hx.1 hx.2
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast h)

end Draw

theorem weighted_count (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v) (hb : z*v ≤ 1)
    (k j : ℕ) : ((classSet (k:=k) bad j).card:ℝ) * (x^2)^j * (z*v)^(2842*k) ≤
    z * ((W x z v 4 ^ 499 * W x z v 6 ^ 141)^k)^2 := by
  rw [← price_sum]
  apply Draw.weighted_count _ (price_nn hx hz hv) hz
  rintro s t ⟨e,f,ha,hl⟩ hs ht
  exact Draw.pair_cost hx hz hv hb ha hl
    (hs ▸ price_le hx hz hv s e) (ht ▸ price_le hx hz hv t f)

end Dense
