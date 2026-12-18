module

public import TSP.Profiles
public import TSP.Mean

@[expose] public section

namespace TSP.Mix
open TSP.Hom TSP.Block

def penultimate : Row := ⟨12,19,20,151,4,1,4,10⟩
def endpoint : Row := ⟨19,20,20,151,4,1,4,10⟩

private theorem factor (p q r s A B K : Nat) :
    (K*B*(p*s))^46 * (K*A*(q*r))^13 =
      (K^59 * ((B*s)^46 * (A*r)^13)) * (p^46*q^13) := by
  rw [show K^59 = K^46*K^13 from Nat.pow_add K 46 13]
  simp only [Nat.mul_pow]
  ac_rfl

private theorem center (r s A B : Nat) :
    (A*B*(r*s))^59 =
      (A^46*B^13 * ((B*s)^46 * (A*r)^13)) * (r^46*s^13) := by
  rw [show (A*B*(r*s))^59 = (A*B*(r*s))^46 * (A*B*(r*s))^13 from
    Nat.pow_add _ 46 13]
  simp only [Nat.mul_pow]
  ac_rfl

theorem product_bound (p q r s A B K : Nat)
    (slack : A^46 * B^13 < K^59)
    (h : 46*(K*B*(p*s)) + 13*(K*A*(q*r)) < (46+13)*(A*B*(r*s))) :
    p^46*q^13 < r^46*s^13 := by
  have a : 0 < A*B*(r*s) := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
  have hab : 0 < A*B := Nat.pos_of_mul_pos_right a
  have hrs : 0 < r*s := Nat.pos_of_mul_pos_left a
  have ha := Nat.pos_of_mul_pos_right hab
  have hb := Nat.pos_of_mul_pos_left hab
  have hr := Nat.pos_of_mul_pos_right hrs
  have hs := Nat.pos_of_mul_pos_left hrs
  have hp : 0 < (B*s)^46 * (A*r)^13 := Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hb hs))
    (Nat.pow_pos (Nat.mul_pos ha hr))
  have t := weightedMean _ _ _ (Nat.le_of_lt h)
  change _ ≤ (A*B*(r*s))^59 at t
  rw [factor, center] at t
  have step := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right slack hp)
    (show 0 < r^46*s^13 from Nat.mul_pos (Nat.pow_pos hr) (Nat.pow_pos hs))
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt t step)

set_option maxHeartbeats 120000000
set_option maxRecDepth 32000

private theorem ev_product (x y : Nat) (p q : Poly) :
    ev x y (mul p q) = ev x y p * ev x y q := by
  cases q with
  | nil => simp [mul, ev]
  | cons a q => exact ev_times x y a q p

def lhs (r : Row) :=
  plus (scale 46 (scale (100000*83200) (mul (top 4 r) (base 6 r))))
       (scale 13 (scale (100000*105335) (mul (top 6 r) (base 4 r))))
def rhs (r : Row) :=
  scale (46+13) (scale (105335*83200) (mul (base 4 r) (base 6 r)))

def strong (r : Row) (x y : Nat) : Prop :=
  ev x y (top 4 r)^46 * ev x y (top 6 r)^13 <
  ev x y (base 4 r)^46 * ev x y (base 6 r)^13

private theorem joint (x y : Nat) (hy : 0 < y) (r : Row)
    (len : (mul (top 4 r) (base 6 r)).length = (mul (top 6 r) (base 4 r)).length)
    (ok : below (lhs r) (rhs r) = true) : strong r x y := by
  have h := (strict x y hy _ _ ok).2
  unfold lhs rhs at h
  rw [ev_plus _ _ _ _ (by simp only [len_scale, len])] at h
  simp only [ev_scale, ev_product] at h
  exact product_bound _ _ _ _ 105335 83200 100000 (by decide +kernel) h

private theorem easy (x y : Nat) (hy : 0 < y) (r : Row)
    (ok : below (top 4 r) (base 4 r) && below (top 6 r) (base 6 r)) : strong r x y := by
  simp only [Bool.and_eq_true] at ok
  exact Nat.mul_lt_mul_of_lt_of_lt
    (Nat.pow_lt_pow_left (strict x y hy _ _ ok.1).2 (by decide))
    (Nat.pow_lt_pow_left (strict x y hy _ _ ok.2).2 (by decide))

theorem sharper (x y : Nat) (hy : 0 < y) :
    strong first x y ∧ strong middle x y ∧ strong penultimate x y ∧ strong endpoint x y :=
  ⟨easy x y hy _ (by decide +kernel), easy x y hy _ (by decide +kernel),
   joint x y hy _ (by decide +kernel) (by decide +kernel),
   joint x y hy _ (by decide +kernel) (by decide +kernel)⟩

end TSP.Mix
