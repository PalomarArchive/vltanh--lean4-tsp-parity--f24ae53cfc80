module
public import TSP.Parity.Payment
public import TSP.Parity.DenseExistence

@[expose] public section
noncomputable section
open Finset
namespace Dense
variable {k : ℕ}

theorem class_ineq (k j : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ((classSet (k:=k) bad j).card:ℝ) * (x^2)^j ≤
      x^2 * ((1-x^2/100000)^2 * (1+x^2)^17052)^k := by
  obtain ⟨z,v,hz,hv,hb,hs,h⟩ := TSP.Mix.partition_bound hx hx1
  have vv : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have wn (i : ℕ) : 0 ≤ W x z v i := sum_nonneg fun _ _ => Block.value_nn hx hz hv _
  have le (i : ℕ) : W x z v i ≤ TSP.Barrier.count i x z v (TSP.Mix.enumerate i) :=
    Block.value_le hx hz hv hb
  have first := (mul_le_mul (pow_le_pow_left₀ (wn 4) (le 4) 499)
    (pow_le_pow_left₀ (wn 6) (le 6) 141) (pow_nonneg (wn 6) _)
    (pow_nonneg ((wn 4).trans (le 4)) _)).trans h
  have n : 0 ≤ W x z v 4 ^ 499 * W x z v 6 ^ 141 :=
    mul_nonneg (pow_nonneg (wn _) _) (pow_nonneg (wn _) _)
  have p := pow_le_pow_left₀ (pow_nonneg n k) (pow_le_pow_left₀ n first k) 2
  apply le_of_mul_le_mul_right _ (show 0 < (z*v)^(2842*k) by positivity)
  apply (weighted_count hx hz hv hb k j).trans
  apply le_trans (mul_le_mul hs p (sq_nonneg _) (sq_nonneg x))
  apply le_of_eq
  rw [← pow_mul, mul_comm k 2, pow_mul, mul_pow _ _ 2, mul_pow _ _ 2, ← pow_mul, ← pow_mul]
  rw [← mul_assoc, mul_pow _ _ k, mul_pow _ _ k, ← mul_assoc, ← pow_mul (z*v)]

open Filter Topology in
theorem rate : Rate (k:=k) bad := by
  refine ⟨?_, fun j _ _ _ hx hx1 _ => class_ineq k j hx hx1⟩
  let f (x : ℝ) := x^2 * ((1-x^2/100000)^2 * (1+x^2)^17052)^k
  have cont : Continuous f := by unfold f; fun_prop
  have lim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using (cont.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
  have h : ((classSet (k:=k) bad 0).card:ℝ) ≤ 0 := by
    apply ge_of_tendsto lim
    exact (show ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one).mono
      fun x hx => by simpa [f] using class_ineq k 0 hx.1 hx.2
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast h)

def flip (s : Bank k) : Bank k := fun p => !(s p)

theorem flip_weight (s : Bank k) : weight (flip s) + weight s = 17052*k := by
  have e : support (flip s) = (support s)ᶜ := by ext; simp [support,flip]
  rw [weight,weight,e,card_compl, Nat.sub_add_cancel (card_le_univ _),stub_card]

theorem flip_completion (s : Bank k) (e : Masks k) :
    ∃ f : Masks k, mixed (flip s) f = mixed s e ∧ ports s e + ports (flip s) f = 2842*k := by
  have t (i : Index k) := Block.complement (arm_size i.2) (unpack k s i) (e i).property
  let f : Masks k := fun i => ⟨(e i).val.map (1-·), (t i).1⟩
  refine ⟨f, sum_congr rfl fun i _ => (t i).2.1, ?_⟩
  rw [ports,ports,← sum_add_distrib]
  apply Eq.trans (b := ∑ i : Index k, arms i.2) (sum_congr rfl fun i _ => (t i).2.2)
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_sum_type,arms,Nat.mul_comm]

theorem good_of_avoids {π : Pairing k} (safe : Avoids π bad) : Good π := by
  intro s t ok e f
  dsimp only
  by_contra! violation
  by_cases h : 2*weight s ≤ 17052*k
  · exact safe s t ok h ⟨e,f,by omega,by omega⟩
  obtain ⟨a,sa,ap⟩ := flip_completion s e
  obtain ⟨b,tb,bp⟩ := flip_completion t f
  have := flip_weight s
  exact safe (flip s) (flip t) (fun i => congrArg Bool.not (ok i))
    (by omega) ⟨a,b,by omega,by omega⟩

/-- **Matching the blocks** (`prop:matching`). The same bijection works for
    all even completions and for every packing of the specified edge sets. -/
theorem graph (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∃ π : Pairing k, Good π ∧ Thin π B := by
  obtain ⟨K,h⟩ := existence B
  refine ⟨K,fun k hk => ?_⟩
  obtain ⟨π,p,q⟩ := h k hk bad rate
  exact ⟨π,good_of_avoids p,q⟩
end Dense
