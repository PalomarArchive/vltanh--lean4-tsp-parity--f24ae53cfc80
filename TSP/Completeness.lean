module

public import TSP.Transfer

@[expose] public section

/-! Completeness costs and connection counts of §§7, 9, 11, 13.
The local choices are encoded by their numbers of edges. Realizing
the traces below by a graph and a tour is a separate obligation. -/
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

/-- Small residuals are collected in a single allowance, measured
    in the same units as the local totals. -/
structure Trace (f : Family) (m u : Nat) where
  pieces : Nat
  short : Nat
  marked : Nat
  longs : List Nat
  g : Nat
  long : ∀ l ∈ longs, g ≤ l
  capacity : longs.sum ≤ 2*m
  parts : pieces ≤ (if f = .two ∨ f = .twoSubcubic then 7 else 1)*u +
    short + marked + longs.length
  raw : Nat
  localBound : raw ≤ f.D*m + (match f with
    | .metric => 2 | .graphic => 6 | .subcubic => 26 | _ => 0) * u
  joined : Nat
  bridgeLoss : Nat
  connect : joined ≤ raw + 4*pieces + bridgeLoss

theorem Trace.upper {f : Family} {m u : Nat} (z : Trace f m u) :
    z.joined ≤ f.D*m + 42*u +
      (4*(z.short + z.marked + z.longs.length) + z.bridgeLoss) := by
  have h := z.parts
  have hh := z.localBound
  have := z.connect
  cases f <;> simp only [Family.D, reduceCtorEq, false_or, or_false, true_or,
    ite_true, ite_false] at * <;> omega

theorem Trace.long_cost {f : Family} {m u : Nat} (z : Trace f m u) :
    z.g*z.longs.length ≤ 2*m := long_bound z.longs _ _ z.long z.capacity

/-- The additive budget is fixed before a source assignment is chosen. -/
theorem Trace.scaled {f : Family} {m u : Nat} (z : Trace f m u)
    (k rate units cost : Nat)
    (extra : k * (rate * (4*(z.short + z.marked + z.longs.length) + z.bridgeLoss))
      ≤ rate*m)
    (lift : units*cost ≤ rate*z.joined) :
    k*(units*cost) ≤ k*(rate*(f.D*m+42*u)) + rate*m := by
  have hu := Nat.le_trans lift (Nat.mul_le_mul_left rate z.upper)
  have ht := Nat.mul_le_mul_left k hu
  rw [Nat.mul_add rate, Nat.mul_add k] at ht
  exact Nat.le_trans ht (Nat.add_le_add_left extra _)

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
