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
def count3 (t : Triple) : ℕ := (t 0).toNat + (t 1).toNat + (t 2).toNat
def ones (s : Bits) := ∑ i, count3 (s i)
def weight {k : ℕ} (s : Bank k) := ∑ i, ones (s i)
def split3 (t : Triple) : ℕ := if count3 t = 0 ∨ count3 t = 3 then 0 else 1
def split (s : Bits) := ∑ i, split3 (s i)
def pos (s : Bits) : ℕ := if ∀ i, count3 (s i) ≠ 0 then 1 else 0
def opp (s : Bits) : ℕ := if (∃ i, count3 (s i) = 0) ∧ (∃ i, count3 (s i) = 3) then 1 else 0
def excess {k : ℕ} (s t : Bank k) : Prop :=
  (∑ i, split (s i)) + (∑ i, split (t i)) < (∑ i, pos (s i)) + (∑ i, pos (t i)) ∧
  (∑ i, split (s i)) + (∑ i, split (t i)) + (∑ i, opp (s i)) + (∑ i, opp (t i)) < k
end Star
