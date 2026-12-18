module
public import TSP.Parity.DenseMoment
public import TSP.Parity.DenseIslands

@[expose] public section
noncomputable section
open Finset
namespace Dense
variable {k B : ℕ}

theorem choose_pairing {P : Bank k → Bank k → Prop} (rate : Rate P)
    (hk : 0 < k) (hl : 34104*B ≤ k)
    (big : 8*budget/17052 + 2*(B:ℝ)*scaleBound (34104*B) < k) :
    ∃ π : Pairing k, Avoids π P ∧ Thin π B := by
  let w : ℝ := 2*(B:ℝ)/k
  have wn : 0 ≤ w := by unfold w; positivity
  have cnt : (∑ π : Pairing k, (amount π (34104*B) : ℝ)) ≤
      scaleBound (34104*B) * mass k := by
    unfold mass
    exact_mod_cast total_amount hk hl
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have h : (∑ π : Pairing k, ((failures P π : ℝ) + w * amount π (34104*B))) <
      ∑ _π : Pairing k, (1:ℝ) := by
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
    apply lt_of_le_of_lt (add_le_add (all_classes rate) (mul_le_mul_of_nonneg_left cnt wn))
    change _ < mass k
    unfold w
    push_cast
    have mp := mass_pos k
    field_simp
    linarith [mul_lt_mul_of_pos_left big mp]
  obtain ⟨π,_,hπ⟩ := exists_lt_of_sum_lt h
  have small : (failures P π : ℝ) < 1 := by
    have : 0 ≤ w * (amount π (34104*B) : ℝ) := by positivity
    linarith
  refine ⟨π, avoids_of_small rate (by exact_mod_cast small), thin_of_amount ?_⟩
  have bound : w * (amount π (34104*B) : ℝ) ≤ 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (failures P π)]
  unfold w at bound
  rw [div_mul_eq_mul_div, div_le_iff₀ kp, one_mul] at bound
  exact_mod_cast bound

/-- The size threshold depends only on the packing parameter.
    The matching may depend on the bad event. -/
theorem existence (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K,
    ∀ P : Bank k → Bank k → Prop, Rate P → ∃ π : Pairing k, Avoids π P ∧ Thin π B := by
  obtain ⟨K,hK⟩ := exists_nat_gt (8*budget/17052 + 2*(B:ℝ)*scaleBound (34104*B))
  refine ⟨K+34104*B+1, fun k hk P rate => choose_pairing rate (by omega) (by omega) ?_⟩
  exact hK.trans_le (by exact_mod_cast (show K ≤ k by omega))
end Dense
