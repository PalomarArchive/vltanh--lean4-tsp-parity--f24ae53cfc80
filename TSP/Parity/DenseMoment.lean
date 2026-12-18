module
public import TSP.Parity.DenseCount
public import TSP.Parity.DenseMode

@[expose] public section
noncomputable section
open Finset
namespace Dense
variable {k j : ℕ}

def mass (k : ℕ) : ℝ := Fintype.card (Pairing k)

theorem mass_pos (k : ℕ) : 0 < mass k := by
  unfold mass
  exact_mod_cast Fintype.card_pos

/-- The mode loses at most 2j+2. The factor x² contributes at most 2j/N. -/
theorem class_bound {P : Bank k → Bank k → Prop} (rate : Rate P)
    (hj : 0 < j) (hu : 2*j ≤ 17052*k) :
    (∑ π : Pairing k, (hits π (classSet P j) : ℝ)) ≤
      mass k * (8/↑(17052*k : ℕ)) * ((j:ℝ)^2 * rho^j) := by
  let n := 17052*k
  have hn : j < n := by unfold n; omega
  have jk : 2*(j:ℝ) ≤ n := by exact_mod_cast hu
  have jp : (1:ℝ) ≤ j := by exact_mod_cast hj
  have dn : 0 < (n:ℝ)-j := by linarith
  have np : (0:ℝ) < n := by linarith
  let x := Real.sqrt ((j:ℝ)/(n-j))
  have hx : 0 < x := Real.sqrt_pos.2 (by positivity)
  have hx1 : x ≤ 1 := Real.sqrt_le_one.2 ((div_le_one dn).mpr (by linarith))
  have eq : x^2 * ((n:ℝ)-j) = (j:ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ dn.ne'
  have scale : (j:ℝ) ≤ 17052*k*x^2 := by
    unfold n at eq
    push_cast at eq
    nlinarith [mul_nonneg (sq_nonneg x) (Nat.cast_nonneg (α := ℝ) j)]
  have err : x^2 * (2*(j:ℝ)+2) ≤ 8/n * (j:ℝ)^2 := by
    have small : x^2 * n ≤ 2*(j:ℝ) := by
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr jk)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right small (show (0:ℝ) ≤ 2*j+2 by positivity)]
  have choose : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hn.le
  have mp := mass_pos k
  have cnt : (∑ π : Pairing k, (hits π (classSet P j) : ℝ)) * (n.choose j : ℝ) ≤
      (classSet P j).card * mass k := by
    unfold mass
    exact_mod_cast count_class P j
  have a := rate.2 j hj hu x hx hx1 eq
  rw [mul_pow, ← pow_mul (1+x^2)] at a
  have mode := mode_bound hu hn (by positivity : 0 < x^2) eq
  have prod := mul_le_mul (decay scale hx1 hx) mode (by positivity) (by unfold rho; positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (n.choose j : ℝ) * (x^2)^j by positivity)
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right cnt (by positivity))
  rw [mul_comm _ (mass k), mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left a mp.le)
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left prod (sq_nonneg x)) mp.le)
  have u := mul_le_mul_of_nonneg_left err
    (show 0 ≤ mass k * rho^j * ((n.choose j : ℝ) * (x^2)^j) by unfold rho; positivity)
  change _ ≤ mass k * (8/n) * ((j:ℝ)^2 * rho^j) * ((n.choose j : ℝ) * (x^2)^j)
  convert u using 1 <;> ring

def failures (P : Bank k → Bank k → Prop) (π : Pairing k) : ℕ :=
  ∑ j ∈ Icc 1 (17052*k/2), hits π (classSet P j)

theorem all_classes {P : Bank k → Bank k → Prop} (rate : Rate P) :
    (∑ π : Pairing k, (failures P π : ℝ)) ≤ mass k * (8/↑(17052*k : ℕ)) * budget := by
  simp only [failures, Nat.cast_sum]
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := Icc 1 (17052*k/2)) (g := fun j : ℕ =>
    mass k * (8/↑(17052*k : ℕ)) * ((j:ℝ)^2 * rho^j))
    (fun j hj => class_bound rate (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)))
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (geometric _) (by have := mass_pos k; positivity)

theorem avoids_of_small {P : Bank k → Bank k → Prop} (rate : Rate P)
    {π : Pairing k} (h : failures P π < 1) : Avoids π P := by
  classical
  intro s t ha hu hp
  have a : (s,t) ∈ classSet P (weight s) :=
    mem_filter.mpr ⟨mem_univ _, rfl, (agrees_weight ha).symm, hp⟩
  have p : 0 < weight s := by
    by_contra! q
    rw [Nat.eq_zero_of_le_zero q] at a
    exact (card_pos.mpr ⟨_,a⟩).ne' rate.1
  have w : weight s ∈ Icc 1 (17052*k/2) := mem_Icc.mpr ⟨p, by omega⟩
  have b : 0 < hits π (classSet P (weight s)) :=
    card_pos.mpr ⟨(s,t), mem_filter.mpr ⟨a,ha⟩⟩
  have c : hits π (classSet P (weight s)) ≤ failures P π :=
    single_le_sum (f := fun j => hits π (classSet P j)) (fun _ _ => Nat.zero_le _) w
  omega
end Dense
