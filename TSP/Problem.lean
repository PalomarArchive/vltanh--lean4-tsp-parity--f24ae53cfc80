module

public import TSP.Decode

@[expose] public section

/-! The target solver and its approximation guarantee. -/
namespace TSP

def Family.D (kind : Family) := kind.base .tree

variable {kind : Family} {path : Bool}

abbrev Solver (kind : Family) (path : Bool) := (t : Target kind path) → Tour t

def Approximates (p q : Nat) (solve : Solver kind path) : Prop :=
  ∀ (t : Target kind path) (w : Tour t), q * (solve t).cost ≤ p * w.cost

end TSP
