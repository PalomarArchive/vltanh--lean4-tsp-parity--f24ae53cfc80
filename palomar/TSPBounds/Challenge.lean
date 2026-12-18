module

public import Std

/-!
# Integer certificates and cost transfer

The homogeneous polynomials bound the tree and star factors on each
interval, including all positive powers. The profile estimates treat
the 7 to 2 and 46 to 13 mixtures. Each inequality is tested on the
parameterized integer cone, including its right endpoint.

The decision theorem takes a realization as an explicit hypothesis.
It uses a trace realizing each assignment, a readout from each tour,
and bounds on rounding and joining costs. The ratios are exact
identities for the specified densities and families.
-/

@[expose] public section

/-!
An exact interval certificate. The list [a₀, …, aₙ] denotes
  a₀ Xⁿ + a₁ Xⁿ⁻¹ Y + ... + aₙ Yⁿ.
The two arguments are the denominator and numerator of a rational.
No subtraction, floating-point operations or casts to real numbers enter
the certificate. Leading or trailing zero coefficients matter.
-/
namespace TSP.Hom

abbrev Poly := List Nat

def ev (x y : Nat) : Poly → Nat
  | [] => 0
  | a :: t => a * x ^ t.length + y * ev x y t

def plus : Poly → Poly → Poly
  | a :: p, b :: q => (a+b) :: plus p q
  | _, _ => []

def scale (a : Nat) : Poly → Poly
  | [] => []
  | b :: t => (a*b) :: scale a t

def line (a b : Nat) (p : Poly) : Poly :=
  plus (scale a (p ++ [0])) (0 :: scale b p)

def lp (a b : Nat) : Nat → Poly
  | 0 => [1]
  | n+1 => line a b (lp a b n)

def change (c d a b : Nat) : Poly → Poly
  | [] => []
  | i :: t => plus (scale i (lp c d t.length)) (line a b (change c d a b t))

def times (b : Nat) (q : Poly) : Poly → Poly
  | [] => List.replicate q.length 0
  | a :: t => plus (scale a ((b :: q) ++ List.replicate t.length 0)) (0 :: times b q t)

end TSP.Hom

namespace TSP.Block
open TSP.Hom

def mul (p q : Poly) : Poly := List.casesOn q [] (fun a t => times a t p)

def mono (n k c : Nat) : Poly :=
  List.replicate k 0 ++ c :: List.replicate (n-k) 0

structure Branch where
  zero : Poly
  one : Poly

def stub : Branch := ⟨[1,0],[0,1]⟩

/-- Even incidence patterns. Incoming index 0 permits zero or two
    selected children, index 1 permits one or three. z.zero marks pure
    vertices and z.one marks vertices with two of the four selected. -/
def join (z u v w : Branch) : Branch :=
  let t i j l := mul (mul i j) l
  let two := plus (t u.one v.one w.zero)
    (plus (t u.one v.zero w.one) (t u.zero v.one w.one))
  let one := plus (t u.one v.zero w.zero)
    (plus (t u.zero v.one w.zero) (t u.zero v.zero w.one))
  ⟨plus (mul z.zero (t u.zero v.zero w.zero)) (mul z.one two),
   plus (mul z.zero (t u.one v.one w.one)) (mul z.one one)⟩

def tree (port z : Branch) : Poly :=
  let leaf := join z stub stub stub
  let outer := join z leaf leaf port
  let bridge := join z outer stub stub
  let middle := join z bridge leaf port
  plus (mul bridge.zero middle.zero) (mul bridge.one middle.one)

/-- Clearing the denominator at each port contributes X² for a zero bit
    and 10 for a one bit. Each vertex contributes 10 or X². -/
def lowTree := tree ⟨[0,0,1],[10,0,0]⟩ ⟨[10,0,0],[0,0,1]⟩
def highTree := tree ⟨[0,0,0,0,1],[1,0,0,0,0]⟩ ⟨[17],[1]⟩

/-- Three triples at the leaves of the star. Entries are their one-counts. -/
structure Triples where
  i : Nat
  j : Nat
  k : Nat

def splitCost (i : Nat) := if i = 1 ∨ i = 2 then 1 else 0
def Triples.splits (r : Triples) := splitCost r.i + splitCost r.j + splitCost r.k
def Triples.has (r : Triples) (i : Nat) : Bool :=
  r.i == i || r.j == i || r.k == i
def Triples.a (r : Triples) := (!r.has 0).toNat
def Triples.c (r : Triples) := (r.has 0 && r.has 3).toNat
def Triples.stubs (r : Triples) := r.i + r.j + r.k

def triples : List Triples :=
  (List.range 4).flatMap fun i =>
  (List.range 4).flatMap fun j =>
  (List.range 4).map fun k => ⟨i,j,k⟩

/-- A split triple has three realizations, a constant triple has one. -/
def starTerm (low : Bool) (r : Triples) : Poly :=
  let s := r.splits
  if low then mono 14 (r.stubs + 4*s - 4*r.a) (3^s * 4^(2+r.a-s))
  else mono 9 (r.stubs + 3 - 6*(r.a+r.c)) (3^s * 32^(3-s-r.c))

def star (low : Bool) : Poly :=
  triples.foldr (fun r sum => plus (starTerm low r) sum)
    (List.replicate (if low then 15 else 10) 0)

/-- Both RHS tables come from the coefficients of (1+X²)^n,
    with an integer factor and possibly a leading monomial. -/
def binomial (n : Nat) : Poly :=
  Nat.rec (motive := fun _ => Poly) [1] (fun _ q => mul q [1,0,1]) n

end TSP.Block

namespace TSP.Rates
open TSP.Hom TSP.Block

/-- Strip the known outer zero coefficients, retaining homogeneous degrees. -/
def low := (lowTree.drop 6).take 29
def high := (highTree.drop 1).take 30

/-- At Y/X the rate P²/R has deficit strictly greater than (Y/X)²/32.
    The second clause clears denominators for all numbers of block pairs. -/
def decay (p r : Poly) (x y : Nat) : Prop :=
  32 * (ev x y p ^ 2 * x^2) + y^2 * ev x y r < 32 * (ev x y r * x^2) ∧
  ∀ n : Nat, (32 * (ev x y p ^ 2 * x^2))^n ≤ ((32*x^2-y^2)*ev x y r)^n

/-- Uniform in the rational point and the number of repetitions.
    The first two clauses cover the parity tree, the last two the star.
    The intervals are (0,1/2], (1/2,1], (0,3/5] and (3/5,1]. -/
theorem uniformDecay (u v : Nat) (hv : 0 < v) :
    decay low (scale (10^20) (binomial 19) ++ List.replicate 18 0) (2*u+2*v) v ∧
    decay high (List.replicate 10 0 ++ scale (17^17) (binomial 19) ++
      List.replicate 10 0) (2*u+2*v) (u+2*v) ∧
    decay (star true) (scale 256 (binomial 9) ++ List.replicate 10 0) (5*u+5*v) (3*v) ∧
    decay (star false) (scale (32^5) (binomial 9)) (5*u+5*v) (3*u+5*v) := by
  sorry

end TSP.Rates

/-! A compressed upper bound on the weighted count of distinct boundary strings.
    Each profile gives the number of odd leaves, multiplicity, and Pareto list
    of (mixed upper vertices, selected ports). See scripts/compressed.py. -/
namespace TSP.Mix
open TSP.Hom TSP.Block

abbrev Profile := Nat × Nat × List (Nat × Nat)

/-- All ordered words of length n over the given alphabet. -/
def words (alphabet : List Nat) (n : Nat) : List (List Nat) :=
  Nat.rec (motive := fun _ => List (List Nat)) [[]]
    (fun _ rest => alphabet.flatMap fun i => rest.map (i :: ·)) n

abbrev MD := Nat × Nat

/-- Keep the Pareto frontier in increasing mixed count. Compare d-m
    by moving the subtracted terms across the inequality. -/
def dominates (a b : MD) : Bool :=
  a.1 ≤ b.1 && b.2 + a.1 ≤ a.2 + b.1

def push (xs : List MD) (a : MD) : List MD :=
  if xs.any (fun b => dominates b a) then xs
  else
    let ys := xs.filter (fun b => !dominates a b)
    (ys.filter (fun b => b.1 < a.1)) ++ [a] ++ (ys.filter (fun b => a.1 < b.1))

/-- For a hub of valence four use all four arm bits. At a hub with
    three arms the parity of its triple forces the central edge. -/
def assignment (h : Nat) (cs es : List Nat) : MD :=
  let mixed (k : Nat) := if k = 1 ∨ k = 2 then 1 else 0
  let hubs := if h = 4 then (if es.sum = 2 then 1 else 0)
              else mixed (es.take 3).sum + mixed (es.drop 3).sum
  let totals := List.zipWith Nat.add cs es
  (hubs + (totals.map mixed).sum, (totals.map (fun n => n%2)).sum)

def oneProfile (h : Nat) (cs : List Nat) : Profile :=
  let masks := (words [0,1] h).filter (fun es => es.sum % 2 == 0)
  let front := masks.foldl (fun fs es => push fs (assignment h cs es)) []
  (cs.sum, 2^(cs.filter (· == 1)).length, front)

/-- Stable insertion, consolidating multiplicities. -/
def collect (ps : List Profile) (a : Profile) : List Profile :=
  let same (b : Profile) := a.1 == b.1 && a.2.2 == b.2.2
  if ps.any same then ps.map (fun b =>
    if same b then (b.1, b.2.1+a.2.1, b.2.2) else b)
  else ps ++ [a]

def enumerate (h : Nat) : List Profile :=
  (words [0,1,2] h).foldl (fun ps cs => collect ps (oneProfile h cs)) []

structure Row where
  lo : Nat
  hi : Nat
  den : Nat
  c : Nat
  i : Nat
  a : Nat
  k : Nat
  num : Nat

def first : Row := ⟨0,9,20,1,0,5,2,1⟩
def middle : Row := ⟨9,12,20,6,2,2,3,1⟩
def last : Row := ⟨3,5,5,15,4,1,4,1⟩

def penultimate : Row := ⟨12,19,20,151,4,1,4,10⟩
def endpoint : Row := ⟨19,20,20,151,4,1,4,10⟩

def tr (r : Row) (p : Poly) := change r.den r.den r.lo r.hi p
def powP (p : Poly) (n : Nat) := Nat.rec (motive := fun _ => Poly) [1] (fun _ q => mul p q) n

def nodes (h : Nat) := h + (if h = 4 then 1 else 2)
def shift (h : Nat) (r : Row) := if r.lo = 0 then 0 else r.k*h
def remove (r : Row) := if r.lo = 0 then 3 else 0

def upper (h : Nat) (r : Row) (f : Profile) : Poly :=
  let u := f.1
  let cut := remove r
  let n0 := r.k-r.i+2
  let n1 := 3-cut
  let n := 10*h - n0*(2*h-u) - n1*u
  let z := r.c*r.a
  let even := tr r (plus (mono n0 0 z) (mono n0 n0 (3*r.num)))
  let odd := tr r (plus (mono n1 n1 z) (mono n1 (r.k-r.i+1-cut) (3*r.num)))
  let option (md : Nat × Nat) :=
    let m := md.1
    let d := md.2
    let e := shift h r + cut*u + r.k*m - r.i*m - r.k*d
    let c := r.num^m*r.c^(nodes h-m)*r.a^(nodes h+d-m)
    tr r (mono n e c)
  let best := f.2.2.foldr (fun md prev => List.zipWith Nat.max (option md) prev)
    (List.replicate (n+1) 0)
  scale f.2.1 (mul (mul (powP even (2*h-u)) (powP odd u)) best)

def actualTop (h : Nat) (r : Row) : Poly :=
  (enumerate h).foldr
    (fun f p => plus (upper h r f) p) (List.replicate (10*h+1) 0)

def base (h : Nat) (r : Row) : Poly :=
  let e := shift h r - r.i*(h/2)
  let c := r.num^(h/2)*((r.c*r.a)^(2*h+nodes h)/r.c^(h/2))
  tr r (mul (mono (4*h) e c) (binomial (3*h)))

def actualRate (r : Row) (x y : Nat) : Prop :=
  ∀ n : Nat, 0 < n →
    (ev x y (actualTop 4 r) ^ 7 * ev x y (actualTop 6 r) ^ 2)^n <
    (ev x y (base 4 r) ^ 7 * ev x y (base 6 r) ^ 2)^n

def sharpRate (r : Row) (x y : Nat) : Prop :=
  ∀ n : Nat, 0 < n →
    (ev x y (actualTop 4 r) ^ 46 * ev x y (actualTop 6 r) ^ 13)^n <
    (ev x y (base 4 r) ^ 46 * ev x y (base 6 r) ^ 13)^n

end TSP.Mix

namespace TSP.Rates
open TSP.Mix

/-- Each of the three transformed envelopes gives strict decay for every
    positive power of the seven-to-two product, including the last endpoint. -/
theorem mixture (x y : Nat) (hy : 0 < y) :
    actualRate first x y ∧ actualRate middle x y ∧ actualRate last x y := by
  sorry


/-- A second mixture uses 46 four-port and 13 six-port blocks.
    The upper range is split at the rational point 19/20. -/
theorem weightedMixture (x y : Nat) (hy : 0 < y) :
    sharpRate first x y ∧ sharpRate middle x y ∧
    sharpRate penultimate x y ∧ sharpRate endpoint x y := by
  sorry

end TSP.Rates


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

namespace TSP.Mixed
/-- The ratio of the no and yes baselines is (D + H)/D. -/
def limit (d : Density) (f : Family) (p q : Nat) : Prop :=
  0 < f.base d ∧ q * (f.base d + d.H) = p * f.base d

end TSP.Mixed

namespace TSP.Mixed
theorem decision (d : Density) (f : Family) (path : Bool) (p q : Nat)
    (ratio : p * f.base d < q * (f.base d + d.H)) {X : Type} (s : Source X)
    (g : Realization s f path (precision p q d) d) (o : Tour g.target)
    (approx : ∀ u : Tour g.target, q * o.cost ≤ p * u.cost) :
    (s.Yes (precision p q d) → g.accept p q o = true) ∧
    (s.No (precision p q d) → g.accept p q o = false) := by
  sorry

theorem ratios :
    limit .tree .metric 69 68 ∧ limit .tree .graphic 153 152 ∧
    limit .tree .subcubic 177 176 ∧ limit .tree .two 403 402 ∧
    limit .tree .twoSubcubic 411 410 ∧
    limit .mixture .metric 1359 1339 ∧ limit .mixture .graphic 3011 2991 ∧
    limit .mixture .subcubic 871 866 ∧
    limit .weighted .metric 8901 8770 ∧ limit .weighted .graphic 19721 19590 ∧
    limit .weighted .subcubic 22819 22688 ∧
    limit .dense .metric 96552 95131 ∧ limit .dense .graphic 30560 30357 ∧
    limit .dense .subcubic 247525 246104 := by
  sorry
end TSP.Mixed
