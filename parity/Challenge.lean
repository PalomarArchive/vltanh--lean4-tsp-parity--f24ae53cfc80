module
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Finset
namespace Star
abbrev I := Fin 3
abbrev Triple := I → Bool
abbrev Bits := I → Triple
abbrev Bank (k : ℕ) := Fin k → Bits
abbrev Stub (k : ℕ) := Fin k × I × I
abbrev Pairing (k : ℕ) := Equiv.Perm (Stub k)
def readBit {k : ℕ} (s : Bank k) (e : Stub k) := s e.1 e.2.1 e.2.2
def agrees {k : ℕ} (π : Pairing k) (s t : Bank k) :=
  ∀ e, readBit s e = readBit t (π e)

variable {k n : ℕ}

/-- Each side has k disjoint stars. For star i the three sorts of edges
    are its port, the three spokes, and the three stubs at each leaf. -/
structure Side (k : ℕ) where
  port : Fin k → Bool
  spoke : Fin k → Triple
  stub : Bank k

def mixed (b : Bool) (t : Triple) : ℕ :=
  if ∀ i, t i = b then 0 else 1

def cost (p : Bool) (a : Triple) (s : Bits) : ℕ :=
  mixed p a + ∑ i, mixed (a i) (s i)
def M (a : Side k) := ∑ i, cost (a.port i) (a.spoke i) (a.stub i)
def D (a : Side k) := ∑ i, (a.port i).toNat

/-- The matching is a bijection from left to right stubs, so endpoints
    are always distinct. A labeling has the same bit at both ends. -/
def Good (π : Pairing k) := ∀ a b : Side k, agrees π a.stub b.stub →
    min (D a + D b) (2*k - (D a + D b)) ≤ M a + M b

/-- Connectivity via the zero-boundary criterion for vertex cuts.
    Constancy at each vertex equates all four incidence bits. -/
def uniform (a : Side k) (v : Bool) :=
  ∀ i, a.port i = v ∧ (∀ j, a.spoke i j = v) ∧ ∀ j l, a.stub i j l = v
def Connected (π : Pairing k) := ∀ a b : Side k, agrees π a.stub b.stub →
    M a + M b = 0 → ∃ v, uniform a v ∧ uniform b v

/-- An occurrence in a closed trail is specified by a star index and
    two of its nine sockets. The two sides alternate. -/
abbrev Visit (k : ℕ) := Fin k × (I × I) × (I × I)
abbrev Route (k n : ℕ) := Fin n → Visit k × Visit k

def advance (i : Fin n) : Fin n := ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def left (r : Route k n) (j : Fin n × Bool) : Stub k :=
  let v := (r j.1).1
  (v.1, if j.2 then v.2.2 else v.2.1)

def right (r : Route k n) (j : Fin n × Bool) : Stub k :=
  if j.2 then ((r j.1).2.1, (r j.1).2.2.1)
  else ((r (advance j.1)).2.1, (r (advance j.1)).2.2.2)

/-- Equality of all matched incidences and no reuse of a matching edge.
    Repeated visits to a star are allowed. -/
def Live (π : Pairing k) (r : Route k n) : Prop :=
  Function.Injective (left r) ∧ ∀ j, π (left r j) = right r j

abbrev Trail (k : ℕ) := Σ n : ℕ, Route k n
def edges (p : Trail k) : Finset (Stub k) := univ.image (left p.2)

/-- Bound edge-disjoint closed trails after contracting each star. The left
    socket identifies its matching edge. A trail uses at least two edges. -/
def Sparse (π : Pairing k) (B : ℕ) :=
  ∀ P : Finset (Trail k), (∀ p ∈ P, 0 < p.1 ∧ Live π p.2) →
    (P : Set (Trail k)).PairwiseDisjoint edges → B * P.card ≤ k


/-- For every reciprocal packing tolerance the inequality holds for
    all labelings on one connected graph at every sufficiently large size. -/
theorem arbitrarilyLarge (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∃ π : Pairing k,
    Good π ∧ Connected π ∧ Sparse π B := by
  sorry
end Star
