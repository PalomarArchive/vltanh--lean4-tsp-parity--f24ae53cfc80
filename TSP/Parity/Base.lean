module
public import TSP.Parity.Spec

@[expose] public section
noncomputable section
open Finset
namespace Star
def split3 (t : Triple) : ℕ := if count3 t = 0 ∨ count3 t = 3 then 0 else 1
def split (s : Bits) := ∑ i, split3 (s i)
def pos (s : Bits) : ℕ := if ∀ i, count3 (s i) ≠ 0 then 1 else 0
def opp (s : Bits) : ℕ := if (∃ i, count3 (s i) = 0) ∧ (∃ i, count3 (s i) = 3) then 1 else 0
def excess {k : ℕ} (s t : Bank k) : Prop :=
  (∑ i, split (s i)) + (∑ i, split (t i)) < (∑ i, pos (s i)) + (∑ i, pos (t i)) ∧
  (∑ i, split (s i)) + (∑ i, split (t i)) + (∑ i, opp (s i)) + (∑ i, opp (t i)) < k
end Star
