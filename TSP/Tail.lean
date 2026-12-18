module

public import TSP.Amplifier

@[expose] public section

/-! An integer first-moment argument for all positive stub counts.
    Write the uniform decay factor as a/(a+1). Both j/N and (j/N)²
    are bounded by j/N in the range used in the manuscript. -/
namespace TSP.Amp

def series (a : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => (a+1)*series a t + (t+1)*a^(t+1)

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => sumTo f t + f (t+1)

/-- Numerator identity for the truncated arithmetico-geometric series.
    The second summand is the exact omitted tail. -/
theorem series_identity (a t : Nat) :
    series a t + (a*(t+1)+a*a)*a^t = a*(a+1)*(a+1)^t := by
  induction t with
  | zero => simp [series, Nat.mul_add, Nat.add_comm]
  | succ t ih =>
    have step : (t+1)*a^(t+1) + (a*(t+1+1)+a*a)*a^(t+1) =
        (a+1)*((a*(t+1)+a*a)*a^t) := by
      rw [Nat.pow_succ]
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [series, Nat.add_assoc, step, ← Nat.mul_add, ih, Nat.pow_succ (a+1)]
    ac_rfl

theorem tail (N c a t : Nat) (f : Nat → Nat)
    (bound : ∀ j, 1 ≤ j → j ≤ t → (N * f j)*(a+1)^j ≤ c*(j*a^j)) :
    N * sumTo f t ≤ c*(a*(a+1)) := by
  have major : (N*sumTo f t)*(a+1)^t ≤ c*series a t := by
    induction t with
    | zero => simp [sumTo, series]
    | succ t ih =>
      have h0 := ih (fun j hj ht => bound j hj (by omega))
      have h1 := bound (t+1) (by omega) (by omega)
      have hc := Nat.add_le_add (Nat.mul_le_mul_left (a+1) h0) h1
      rw [sumTo, Nat.mul_add N, Nat.add_mul, series, Nat.mul_add c]
      have he : N * sumTo f t * (a+1)^(t+1) =
          (a+1)*(N * sumTo f t * (a+1)^t) := by rw [Nat.pow_succ]; ac_rfl
      rw [he, Nat.mul_left_comm c (a+1)]
      exact hc
  have h := Nat.le_trans major (Nat.mul_le_mul_left c
      (Nat.le.intro (series_identity a t)))
  rw [← Nat.mul_assoc c] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by omega))

/-- The pool may already have been filtered for loops. 'short' counts
    exclusions from the cycle bound. A surviving witness is charged
    to its positive stub count, with c including the pool normalization. -/
theorem choose_of_decay {Ω : Type} (pool : List Ω) (G : Ω → Graph) (allBits : Bool)
    (allowed : Ω → Prop) (bad short : Ω → Nat)
    (failCost : ∀ ω ∈ pool, ¬ (G ω).good allBits → 1 ≤ bad ω)
    (shortCost : ∀ ω ∈ pool, ¬ allowed ω → 1 ≤ short ω)
    (N c a t : Nat) (classes : Nat → Nat)
    (partition : total bad pool ≤ sumTo classes t)
    (bound : ∀ j, 1 ≤ j → j ≤ t → (N * classes j)*(a+1)^j ≤ c*(j*a^j))
    (room : c*(a*(a+1)) + N*total short pool < N*pool.length) :
    ∃ ω ∈ pool, allowed ω ∧ (G ω).good allBits := by
  apply choose pool G allBits allowed bad short failCost shortCost
  have hb := Nat.le_trans (Nat.mul_le_mul_left N partition) (tail N c a t classes bound)
  have hlt : N*(total bad pool + total short pool) < N*pool.length := by
    rw [Nat.mul_add]
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt
end TSP.Amp
