module

public import Std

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
def binomial : Nat → Poly
  | 0 => [1]
  | n+1 => mul (binomial n) [1,0,1]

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
