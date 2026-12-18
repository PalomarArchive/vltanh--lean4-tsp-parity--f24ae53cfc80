module
public import TSP.Parity.BarrierWeights
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
open Finset TSP.Mix TSP.Barrier
namespace Dense.Block

abbrev Leaf := Fin 3 → Bool
abbrev Arm := Bool → Leaf
abbrev Bits (h : ℕ) := Fin h → Arm
variable {h : ℕ} {x z v : ℝ}

def ones (s : Bits h) := ∑ i, ∑ b, ∑ j, (s i b j).toNat
def masks (h : ℕ) := (words [0,1] h).filter (fun es => es.sum % 2 == 0)

def weight (t : Leaf) := ∑ j, (t j).toNat
def split (t : Leaf) : ℕ := if weight t = 0 ∨ weight t = 3 then 0 else 1
def pair (a : Arm) := ∑ b, weight (a b) % 2
def counts (s : Bits h) := List.ofFn (fun i => pair (s i))
def splits (s : Bits h) := ∑ i, ∑ b, split (s i b)

/-- Even parity forces the outgoing bit of a leaf to be its socket parity.
    Above the leaves the hub mask determines all port and internal bits. -/
def mixed (s : Bits h) (es : List ℕ) := splits s + (assignment h (counts s) es).1
def ports (s : Bits h) (es : List ℕ) := (assignment h (counts s) es).2

/-- The boundary weight takes the maximum over all even hub masks. -/
def value (x z v : ℝ) (s : Bits h) :=
  x^ones s * z^splits s * maximum z v ((masks h).map (assignment h (counts s)))

end Dense.Block
