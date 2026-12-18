module

public import Std

@[expose] public section

/-! Integer costs and the hypotheses on a realization of a signed XOR system. -/
namespace TSP
variable {X Y : Type}

def total (f : X → Nat) (xs : List X) := (xs.map f).sum

structure Port where
  positive : Bool
  selected : Bool

def signed (positive value : Bool) := if positive then value else !value
def Port.norm (p : Port) := signed p.positive p.selected
def Port.loss (value : Bool) (p : Port) : Nat := if p.norm = value then 0 else 1

def minority (ps : List Port) :=
  min (total (Port.loss true) ps) (total (Port.loss false) ps)

def majority (ps : List Port) : Bool :=
  decide (total (Port.loss true) ps ≤ total (Port.loss false) ps)

structure Lit (X : Type) where
  name : X
  port : Port

def Lit.before (l : Lit X) := l.port.selected
def Lit.after (σ : X → Bool) (l : Lit X) := signed l.port.positive (σ l.name)

structure Clause (X : Type) where
  a : Lit X
  b : Lit X
  c : Lit X

def Clause.slots (e : Clause X) := [e.a, e.b, e.c]
def Clause.active (v : Lit X → Bool) (e : Clause X) : Nat :=
  (v e.a).toNat + (v e.b).toNat + (v e.c).toNat

def Clause.bad (v : Lit X → Bool) (e : Clause X) : Nat :=
  if e.active v % 2 = 0 then 1 else 0

/-- Occurrences are matched bijectively up to reordering. In particular,
    duplicate clauses cannot share a port without a copy in the port list. -/
structure Wiring (X : Type) where
  vars : List X
  ports : X → List Port
  eqs : List (Clause X)
  incidence : (eqs.flatMap Clause.slots).Perm
    (vars.flatMap fun x => (ports x).map (fun p => (⟨x,p⟩ : Lit X)))

def Wiring.rawBad (w : Wiring X) := total (Clause.bad Lit.before) w.eqs
def Wiring.violations (w : Wiring X) (σ : X → Bool) := total (Clause.bad (Lit.after σ)) w.eqs

/-- The stem incidence has multiplicity 1 or 2. h is the number of single
    literal rails and a counts isolated literal vertices after deletion. -/
structure Equation where
  h : Nat
  a : Nat
  s : Nat
  hh : h ≤ 3
  hs : 1 ≤ s
  ht : s ≤ 2
  parity : (h + s) % 2 = 0

/-- Checker density A/H means that H J = A m for J checkers and m equations. -/
structure Density where
  A : Nat
  H : Nat
  pos : 0 < H

def Density.star : Density := ⟨12, 1, by decide⟩
def Density.tree : Density := ⟨10, 1, by decide⟩
def Density.mixture : Density := ⟨393, 40, by decide⟩
def Density.weighted : Density := ⟨1287, 131, by decide⟩
def Density.dense : Density := ⟨27921, 2842, by decide⟩

inductive Model where | star | clique | cubic
  deriving DecidableEq, Repr

def Model.checkBase : Model → Nat | .cubic => 16 | _ => 6
def Model.eqBase : Model → Nat | .star => 8 | .clique => 10 | .cubic => 16

/-- Half-unit baseline at the specified checker density, multiplied by H. -/
def Model.base (r : Model) (d : Density) := match r with
  | .star => 6*d.A + 8*d.H
  | .clique => 14*d.A + 12*d.H
  | .cubic => 16*d.A + 16*d.H

def Model.lift (r : Model) (J m : Nat) := match r with
  | .clique => 8*J + 2*m
  | _ => 0

/-- Edges count arms in the star model and internal edges in the other models.
    Credits are in half-units. -/
structure Row (r : Model) where
  e : Equation
  edges : Nat
  degree : match r with
    | .star => 6 ≤ edges + e.h + 2 * e.a
    | .clique => 6 + e.s % 2 ≤ 2 * edges + e.h + 2 * e.a
    | .cubic => 12 ≤ 2 * edges + e.h + 2 * e.a + e.s

def Row.charge {r : Model} (z : Row r) : Nat :=
  match r with
  | .star => z.edges + z.e.h + 2*z.e.s + 4*z.e.a
  | .clique => 2*z.edges + z.e.h + 3*z.e.s + 4*z.e.a
  | .cubic => 2*z.edges + z.e.h + 4*z.e.a + (if z.e.s = 1 then 5 else 8)

/-- The checker groups and equation rows must account for the same labelled occurrences. -/
structure Ledger (r : Model) (w : Wiring X) (Y : Type) (d : Density := .tree) where
  groups : X → List Y
  checkCost : Y → Nat
  mix : Y → Nat
  localCost : ∀ c, r.checkBase + 2 * mix c ≤ checkCost c
  amp : ∀ x ∈ w.vars, minority (w.ports x) ≤ total mix (groups x)
  count : d.H * (w.vars.flatMap groups).length = d.A * w.eqs.length
  rows : List (Row r)
  active : rows.map (fun z => z.e.h) = w.eqs.map (Clause.active Lit.before)

def Ledger.bill {r : Model} {w : Wiring X} {d : Density} (l : Ledger r w Y d) :=
  total l.checkCost (w.vars.flatMap l.groups) + total Row.charge l.rows +
    r.lift (w.vars.flatMap l.groups).length w.eqs.length

inductive Family where
  | metric
  | graphic
  | subcubic
  | two
  | twoSubcubic
  deriving DecidableEq, Repr

def Family.base (f : Family) (d : Density) := match f with
  | .metric => Model.star.base d
  | .graphic => Model.clique.base d
  | .subcubic => Model.cubic.base d
  | .two => 402*d.H
  | .twoSubcubic => 410*d.H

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

/-- The value of a source equation ignores the selected rail fields. -/
structure Source (X : Type) where
  eqs : List (Clause X)
  nonempty : 0 < eqs.length

namespace Source

def m (s : Source X) := s.eqs.length
def unsat (s : Source X) (σ : X → Bool) := total (Clause.bad (Lit.after σ)) s.eqs

/-- ε = 1/(42k). The no condition is the exact integer form of
    u/m ≥ 1/2 − ε. -/
def Yes (s : Source X) (k : Nat) : Prop := ∃ σ, 42*k*s.unsat σ ≤ s.m
def No (s : Source X) (k : Nat) : Prop :=
  ∀ σ, 21*k*s.m ≤ 42*k*s.unsat σ + s.m
end Source

/-- The ledger uses half-units. Jump accounting uses four times the baseline
    vertex count plus four times the number of jumps. -/
inductive Evidence (w : Wiring X) (D charge : Nat) (d : Density := .tree) : Prop where
  | ledger {r : Model} {Y : Type} (l : Ledger r w Y d)
      (base : D = r.base d) (paid : l.bill ≤ charge)
  | jumps (mixed : X → Nat) (j dc de ds v : Nat)
      (amp : ∀ x ∈ w.vars, minority (w.ports x) ≤ mixed x)
      (check : total mixed w.vars ≤ dc) (eq : w.rawBad ≤ de + ds)
      (deficit : dc + de + ds ≤ 2*j) (base : D*w.eqs.length = d.H*(4*v))
      (paid : 4*(v+j) ≤ charge)

/-- A readout remembers the original signed formula even though rail
    selection may differ for each tour. -/
structure Readout (s : Source X) (D : Nat) (d : Density := .tree) where
  w : Wiring X
  size : w.eqs.length = s.m
  same : ∀ σ, w.violations σ = s.unsat σ
  charge : Nat
  paid : Evidence w D charge d

/-- The local cost and joining cost of an assignment with u violated equations.
    The list of long cycles has total length at most the edge capacity. -/
structure Encode.Trace (f : Family) (m u : Nat) (d : Density := .tree) where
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
  localBound : d.H * raw ≤ f.base d*m + d.H * (match f with
    | .metric => 2 | .graphic => 6 | .subcubic => 26 | _ => 0) * u
  joined : Nat
  bridgeLoss : Nat
  connect : joined ≤ raw + 4*pieces + bridgeLoss

/-- Cost units are fixed per instance. The route and projection compare the
    actual permutation cost against the trace and the readout, respectively. -/
structure Realization (s : Source X) (f : Family) (path : Bool) (k : Nat) (d : Density := .tree) where
  target : Target f path
  rate : Nat
  units : Nat
  rate_pos : 0 < rate
  units_pos : 0 < units
  route : (X → Bool) → Tour target
  trace : ∀ σ, Encode.Trace f s.m (s.unsat σ) d
  smallComponents : ∀ σ,
    k * (rate * (4*((trace σ).short + (trace σ).marked + (trace σ).longs.length)
      + (trace σ).bridgeLoss)) ≤ rate*s.m
  realize : ∀ σ, units*(route σ).cost ≤ rate*(trace σ).joined
  read : Tour target → Readout s (f.base d) d
  project : ∀ t, k*(rate*(read t).charge) ≤ k*(units*t.cost) + rate*s.m

def precision (p q : Nat) (d : Density := .tree) := 2*d.H*p + 2*d.H*q + 1

def Realization.accept {f : Family} {s : Source X} {k : Nat} {d : Density}
    (g : Realization s f path k d) (p q : Nat) (o : Tour g.target) : Bool :=
  decide (q * (k * (d.H * (g.units * o.cost))) ≤ p * ((k * f.base d + 2*d.H) * (g.rate*s.m)))

end TSP
