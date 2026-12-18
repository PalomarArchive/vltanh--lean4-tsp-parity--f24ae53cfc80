module
public import TSP.Parity.DenseMoment
public import TSP.Parity.DenseIslands

@[expose] public section
noncomputable section
open Finset
namespace Dense.Draw
variable {width k B : ℕ}

theorem choose_pairing (lo : 2 ≤ width) (hi : width ≤ 17052)
    {P : Bank width k → Bank width k → Prop} (rate : Rate P)
    (hk : 0 < k) (hl : 2*width*B ≤ k)
    (big : 8*budget/width + 2*(B:ℝ)*scaleBound width (2*width*B) < k) :
    ∃ π : Pairing width k, Avoids π P ∧ Thin π B := by
  let w : ℝ := 2*(B:ℝ)/k
  have wn : 0 ≤ w := by unfold w; positivity
  have cnt : (∑ π : Pairing width k, (amount π (2*width*B) : ℝ)) ≤
      scaleBound width (2*width*B) * mass width k := by
    unfold mass
    exact_mod_cast total_amount lo hk hl
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have h : (∑ π : Pairing width k, ((failures P π : ℝ) + w * amount π (2*width*B))) <
      ∑ _π : Pairing width k, (1:ℝ) := by
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
    apply lt_of_le_of_lt (add_le_add (all_classes hi rate) (mul_le_mul_of_nonneg_left cnt wn))
    change _ < mass width k
    unfold w
    push_cast
    have mp := mass_pos width k
    have pw : 0 < (width:ℝ) := by exact_mod_cast (show 0 < width by omega)
    field_simp at big ⊢
    linarith
  obtain ⟨π,_,hπ⟩ := exists_lt_of_sum_lt h
  have small : (failures P π : ℝ) < 1 := by
    have : 0 ≤ w * (amount π (2*width*B) : ℝ) := by positivity
    linarith
  refine ⟨π, avoids_of_small rate (by exact_mod_cast small), thin_of_amount lo ?_⟩
  have bound : w * (amount π (2*width*B) : ℝ) ≤ 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (failures P π)]
  unfold w at bound
  rw [div_mul_eq_mul_div, div_le_iff₀ kp, one_mul] at bound
  exact_mod_cast bound

/-- The size threshold depends only on the packing parameter.
    The matching may depend on the bad event. -/
theorem existence (width : ℕ) (lo : 2 ≤ width) (hi : width ≤ 17052) (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K,
    ∀ P : Bank width k → Bank width k → Prop, Rate P → ∃ π : Pairing width k, Avoids π P ∧ Thin π B := by
  obtain ⟨K,hK⟩ := exists_nat_gt (8*budget/width + 2*(B:ℝ)*scaleBound width (2*width*B))
  refine ⟨K+2*width*B+1, fun k hk P rate => choose_pairing lo hi rate (by omega) (by omega) ?_⟩
  exact hK.trans_le (by exact_mod_cast (show K ≤ k by omega))
end Dense.Draw

namespace Dense
theorem existence (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K,
    ∀ P : Bank k → Bank k → Prop, Rate P → ∃ π : Pairing k, Avoids π P ∧ Thin π B :=
  Draw.existence 17052 (by decide) le_rfl B
end Dense
