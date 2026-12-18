module

public import TSP.Transfer

@[expose] public section

/-! Assignment costs and the component allowance for a supplied trace. -/
namespace TSP.Encode

def violation (h : Nat) := if h % 2 = 0 then 1 else 0
def stem (h : Nat) := 1 + violation h
def cliqueEdges (h : Nat) := if h = 0 then 4 else if h = 3 then 2 else 3

theorem equation (h : Nat) (bound : h ≤ 3) :
    (h + stem h) % 2 = 0 ∧
    (6-h) + h + 2*stem h = 8+2*violation h ∧
    2*cliqueEdges h + h + 3*stem h = 10+4*violation h := by
  have hs : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  rcases hs with rfl | rfl | rfl | rfl <;> decide

/-- Any cycles avoiding marked edges are long. Use the sum of the
    capacities of the edge-disjoint pieces of the occurrence multigraph. -/
theorem long_bound (lengths : List Nat) (g m : Nat)
    (long : ∀ l ∈ lengths, g ≤ l) (capacity : lengths.sum ≤ 2*m) :
    g*lengths.length ≤ 2*m := by
  apply Nat.le_trans _ capacity
  clear capacity
  induction lengths with
  | nil => simp
  | cons l ls ih =>
    have hl := long l (by simp)
    have ht := ih (fun a ha => long a (by simp [ha]))
    rw [List.length_cons, Nat.mul_succ, List.sum_cons]
    omega

variable {f : Family} {m u : Nat} {d : Density}

theorem Trace.upper (z : Trace f m u d) :
    d.H*z.joined ≤ f.base d*m + d.H*(42*u) +
      d.H*(4*(z.short + z.marked + z.longs.length) + z.bridgeLoss) := by
  have h := Nat.mul_le_mul_left d.H z.parts
  have hh := z.localBound
  have hj := Nat.mul_le_mul_left d.H z.connect
  cases f <;> simp only [reduceCtorEq, false_or, or_false, ite_true, ite_false,
    Nat.mul_add, Nat.mul_assoc d.H, Nat.mul_left_comm d.H 2, Nat.mul_left_comm d.H 4,
    Nat.mul_left_comm d.H 6, Nat.mul_left_comm d.H 7, Nat.mul_left_comm d.H 26,
    Nat.mul_left_comm d.H 42, Nat.zero_mul, Nat.one_mul, Nat.mul_zero] at * <;> omega

theorem Trace.long_cost (z : Trace f m u d) :
    z.g*z.longs.length ≤ 2*m := long_bound z.longs _ _ z.long z.capacity

/-- The additive budget is fixed before a source assignment is chosen. -/
theorem Trace.scaled (z : Trace f m u d)
    (k rate units cost : Nat)
    (extra : k * (rate * (4*(z.short + z.marked + z.longs.length) + z.bridgeLoss))
      ≤ rate*m)
    (lift : units*cost ≤ rate*z.joined) :
    k*(d.H*(units*cost)) ≤ k*(rate*(f.base d*m+d.H*(42*u))) + d.H*(rate*m) := by
  have hl := Nat.mul_le_mul_left d.H lift
  rw [Nat.mul_left_comm d.H rate] at hl
  have hu := Nat.le_trans hl (Nat.mul_le_mul_left rate z.upper)
  have ht := Nat.mul_le_mul_left k hu
  rw [Nat.mul_add rate, Nat.mul_add k, Nat.mul_left_comm rate d.H,
    Nat.mul_left_comm k d.H (rate * _)] at ht
  exact Nat.le_trans ht (Nat.add_le_add_left (Nat.mul_le_mul_left d.H extra) _)

/-- Substitution of a single cost-one or cost-two step, used for the
    strengthened triangle inequality. The smaller length is b, the
    larger one is 2a, with β = a/b. -/
theorem beta_triangle (a b x y z : Nat) (hx : b ≤ x) (hy : b ≤ y)
    (hz : z ≤ 2*a) : b*z ≤ a*(x+y) := by
  have ht : 2*b ≤ x+y := by omega
  calc
    b*z ≤ b*(2*a) := Nat.mul_le_mul_left b hz
    _ = a*(2*b) := by ac_rfl
    _ ≤ a*(x+y) := Nat.mul_le_mul_left a ht

theorem beta_cost (a b n jumps : Nat) (h : b ≤ 2*a) (hj : jumps ≤ n) :
    b*(n-jumps) + 2*a*jumps = b*n + (2*a-b)*jumps := by
  have h1 := congrArg (fun t => b*t) (Nat.sub_add_cancel hj)
  have h2 := congrArg (fun t => t*jumps) (Nat.sub_add_cancel h)
  simp only [Nat.mul_add, Nat.add_mul] at h1 h2
  omega

end TSP.Encode
