module

public import Std

@[expose] public section

/-! Counts and costs in §§6–9. Costs are in half-units, except where noted. -/
namespace TSP

/-- After deleting doubled rails, f is the total forced multiplicity.
    Positive and negative single rails contribute i and j. -/
structure Checker where
  i : Nat
  j : Nat
  f : Nat
  hi : i ≤ 2
  hj : j ≤ 2
  hf : 2 ≤ f
  pos : (f + i) % 2 = 0
  neg : (f + j) % 2 = 0

namespace Checker
def ones (c : Checker) : Nat := c.i + (2 - c.j)
def mix (c : Checker) : Nat := if c.ones = 2 then 1 else 0
def charge (c : Checker) : Nat :=
  2 * c.f + c.i + c.j + (if c.i + c.j = 0 then 4 else 0)

theorem parity (c : Checker) : c.ones % 2 = 0 := by
  rcases c with ⟨i, j, f, hi, hj, hf, hp, hn⟩
  simp only [ones]
  omega

theorem penalty (c : Checker) : 6 + 2 * c.mix ≤ c.charge := by
  rcases c with ⟨i, j, f, hi, hj, hf, hp, hn⟩
  simp only [charge, mix, ones]
  by_cases h : i + (2 - j) = 2 <;> by_cases g : i + j = 0 <;> simp only [h, g, ite_true, ite_false] <;> omega
end Checker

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

namespace Equation
def bad (e : Equation) : Nat := if e.h % 2 = 0 then 1 else 0

theorem star (e : Equation) (arms : Nat)
    (deg : 6 ≤ arms + e.h + 2 * e.a) :
    8 + 2 * e.bad ≤ arms + e.h + 2 * e.s + 4 * e.a := by
  have := e.parity
  have := e.hs
  have := e.ht
  unfold bad
  by_cases h : e.h % 2 = 0 <;> simp [h] <;> omega

theorem clique (e : Equation) (internal : Nat)
    (deg : 6 + e.s % 2 ≤ 2 * internal + e.h + 2 * e.a) :
    10 + 2 * e.bad ≤ 2 * internal + e.h + 3 * e.s + 4 * e.a := by
  have := e.parity
  have := e.hs
  have := e.ht
  unfold bad
  by_cases h : e.h % 2 = 0 <;> simp [h] <;> omega

theorem subcubic (e : Equation) (internal : Nat)
    (deg : 12 ≤ 2 * internal + e.h + 2 * e.a + e.s) :
    16 + 2 * e.bad ≤ 2 * internal + e.h + 4 * e.a + (if e.s = 1 then 5 else 8) := by
  have := e.parity
  have := e.hs
  have := e.ht
  unfold bad
  by_cases h : e.h % 2 = 0 <;> by_cases g : e.s = 1 <;> simp [h, g] <;> omega
end Equation
end TSP
