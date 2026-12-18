module

public import Std

@[expose] public section

namespace TSP.Mix

/-- Two-point AM-GM with integral weights and an integral upper mean. -/
def Mean (a b : Nat) : Prop := ∀ x y t : Nat,
  a*x + b*y ≤ (a+b)*t → x^a * y^b ≤ t^(a+b)

theorem Mean.swap {a b : Nat} (g : Mean a b) : Mean b a := by
  intro x y t h
  rw [Nat.mul_comm, Nat.add_comm b a]
  exact g y x t (by rw [Nat.add_comm, Nat.add_comm a b]; exact h)

private theorem pair (x y t : Nat) (hx : x ≤ t) (hy : t ≤ y) :
    x*y ≤ (x+y-t)*t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hy
  rw [show x+(t+s)-t = x+s by omega, Nat.mul_add, Nat.add_mul, Nat.mul_comm s t]
  have h := Nat.mul_le_mul_right s hx
  omega

theorem Mean.step {a b : Nat} (g : Mean a b) (hb : 0 < b) : Mean (a+b) b := by
  intro x y t h
  by_cases low : x ≤ t ∧ y ≤ t
  · rw [Nat.pow_add t]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left low.1 _) (Nat.pow_le_pow_left low.2 _)
  have cross : x ≤ t ∧ t ≤ y ∨ y ≤ t ∧ t ≤ x := by
    by_cases lo : x ≤ t ∨ y ≤ t
    · omega
    have bad := Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left (show t < x by omega)
      (show 0 < a+b by omega)) (Nat.mul_lt_mul_of_pos_left (show t < y by omega) hb)
    rw [← Nat.add_mul] at bad
    omega
  have hp : x*y ≤ (x+y-t)*t := by
    rcases cross with h1 | h2
    · exact pair x y t h1.1 h1.2
    · rw [Nat.mul_comm x y, Nat.add_comm x y]
      exact pair y x t h2.1 h2.2
  have hh : a*x + b*(x+y-t) ≤ (a+b)*t := by
    rw [Nat.add_mul (a+b) b, Nat.add_mul a b x] at h
    rw [Nat.mul_sub, Nat.mul_add]
    have hsum : b*t ≤ b*x+b*y := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left b (by omega)
    omega
  have bound := Nat.mul_le_mul_left (x^a) (Nat.pow_le_pow_left hp b)
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.mul_assoc, ← Nat.mul_assoc] at bound
  rw [Nat.pow_add x, Nat.pow_add t (a+b)]
  exact Nat.le_trans bound (Nat.mul_le_mul_right _ (g _ _ _ hh))

/-- Euclidean addition chain for 46 and 13. -/
theorem weightedMean : Mean 46 13 := by
  have start : Mean 0 1 := by intro x y t h; simpa using h
  have a : Mean 1 1 := start.step (by decide)
  have b : Mean 6 1 := ((((a.step (by decide)).step (by decide)).step
    (by decide)).step (by decide)).step (by decide)
  have c : Mean 7 6 := b.swap.step (by decide)
  have d : Mean 13 7 := c.swap.step (by decide)
  exact ((d.swap.step (by decide)).step (by decide)).step (by decide)

end TSP.Mix
