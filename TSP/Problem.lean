module

public import TSP.Decode

@[expose] public section

/-! Target instances and the source promise. Vertex labels are Fin n.
    All target distances are integers after the uniform scaling of §9. -/
namespace TSP

inductive Family where
  | metric
  | graphic
  | subcubic
  | two
  | twoSubcubic
  deriving DecidableEq, Repr

def Family.D : Family → Nat
  | .metric => 68
  | .graphic => 152
  | .subcubic => 176
  | .two => 402
  | .twoSubcubic => 410

structure Metric where
  n : Nat
  size : 3 ≤ n
  d : Fin n → Fin n → Nat
  diag : ∀ i j, d i j = 0 ↔ i = j
  symm : ∀ i j, d i j = d j i
  triangle : ∀ i j k, d i k ≤ d i j + d j k

namespace Metric
/-- Each nonunit distance can be shortened by taking a unit edge.
    Together with the triangle inequality this describes the graph metric. -/
def graphic (g : Metric) : Prop :=
  ∀ i j, i ≠ j → ∃ z, g.d i z = 1 ∧ g.d i j = 1 + g.d z j

def maxUnitDegree (g : Metric) (k : Nat) : Prop :=
  ∀ i, ((List.finRange g.n).filter (fun j => g.d i j == 1)).length ≤ k

def two (g : Metric) : Prop := ∀ i j, g.d i j ≤ 2

def fits (g : Metric) : Family → Prop
  | .metric => True
  | .graphic => g.graphic ∧ g.maxUnitDegree 4
  | .subcubic => g.graphic ∧ g.maxUnitDegree 3
  | .two => g.two ∧ g.maxUnitDegree 4
  | .twoSubcubic => g.two ∧ g.maxUnitDegree 3

def along (g : Metric) (finish : Option (Fin g.n)) :
    Fin g.n → List (Fin g.n) → Nat
  | i, [] => match finish with | none => 0 | some j => g.d i j
  | i, j :: js => g.d i j + along g finish j js
end Metric

/-- path = true requires the prescribed endpoints. -/
structure Target (kind : Family) (path : Bool) where
  g : Metric
  ok : g.fits kind
  ends : Option (Fin g.n × Fin g.n)
  mode : ends.isSome = path
  distinct : ∀ s t, ends = some (s,t) → s ≠ t

variable {kind : Family} {path : Bool}

structure Tour (t : Target kind path) where
  order : List (Fin t.g.n)
  visits : order.Perm (List.finRange t.g.n)
  respects : ∀ i j, t.ends = some (i,j) →
    order.head? = some i ∧ order.getLast? = some j

def Tour.cost {t : Target kind path} (walk : Tour t) : Nat :=
  match walk.order with
  | [] => 0
  | i :: tail => t.g.along (if path then none else some i) i tail

abbrev Solver (kind : Family) (path : Bool) := (t : Target kind path) → Tour t

def Approximates (p q : Nat) (solve : Solver kind path) : Prop :=
  ∀ (t : Target kind path) (w : Tour t), q * (solve t).cost ≤ p * w.cost

/-- The value of a source equation ignores the selected rail fields. -/
structure Source (X : Type) where
  eqs : List (Clause X)
  nonempty : 0 < eqs.length

namespace Source
variable {X : Type}

def m (s : Source X) := s.eqs.length
def unsat (s : Source X) (σ : X → Bool) := total (Clause.bad (Lit.after σ)) s.eqs

/-- ε = 1/(42k). The no condition is the exact integer form of
    u/m ≥ 1/2 − ε. -/
def Yes (s : Source X) (k : Nat) : Prop := ∃ σ, 42*k*s.unsat σ ≤ s.m
def No (s : Source X) (k : Nat) : Prop :=
  ∀ σ, 21*k*s.m ≤ 42*k*s.unsat σ + s.m
end Source
end TSP
