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

def shapes4 : List Profile := [
  (0, 1, [(0, 0)]),
  (1, 8, [(1, 1)]),
  (2, 4, [(1, 0), (2, 2), (3, 4)]),
  (2, 24, [(2, 2)]),
  (3, 24, [(2, 1), (3, 3)]),
  (3, 32, [(3, 3)]),
  (4, 6, [(1, 2), (2, 4)]),
  (4, 48, [(3, 2), (4, 4)]),
  (4, 16, [(4, 4)]),
  (5, 24, [(2, 3)]),
  (5, 32, [(3, 1), (4, 3)]),
  (6, 4, [(1, 4)]),
  (6, 24, [(2, 2), (3, 4)]),
  (7, 8, [(1, 3)]),
  (8, 1, [(0, 4)])]

def shapes6 : List Profile := [
  (0, 1, [(0, 0)]),
  (1, 12, [(1, 1)]),
  (2, 6, [(1, 0), (2, 2), (5, 6)]),
  (2, 60, [(2, 2)]),
  (3, 60, [(2, 1), (3, 3)]),
  (3, 160, [(3, 3)]),
  (4, 6, [(1, 2), (4, 6)]),
  (4, 9, [(2, 2), (3, 4), (4, 6)]),
  (4, 216, [(3, 2), (4, 4)]),
  (4, 24, [(3, 2), (6, 6)]),
  (4, 240, [(4, 4)]),
  (5, 48, [(2, 3)]),
  (5, 72, [(3, 3), (4, 5)]),
  (5, 144, [(4, 3)]),
  (5, 336, [(4, 3), (5, 5)]),
  (5, 192, [(5, 5)]),
  (6, 20, [(2, 4), (3, 6)]),
  (6, 72, [(3, 2), (4, 4), (5, 6)]),
  (6, 144, [(3, 4)]),
  (6, 144, [(4, 4)]),
  (6, 288, [(5, 4)]),
  (6, 192, [(5, 4), (6, 6)]),
  (6, 64, [(6, 6)]),
  (7, 48, [(2, 3), (3, 5)]),
  (7, 72, [(3, 5)]),
  (7, 288, [(4, 3), (5, 5)]),
  (7, 192, [(4, 5)]),
  (7, 192, [(5, 1), (6, 5)]),
  (8, 6, [(1, 4), (2, 6)]),
  (8, 9, [(2, 6)]),
  (8, 144, [(3, 4)]),
  (8, 96, [(3, 4), (4, 6)]),
  (8, 144, [(4, 2), (5, 4), (6, 6)]),
  (8, 96, [(4, 2), (5, 6)]),
  (9, 60, [(2, 5)]),
  (9, 160, [(3, 3), (4, 5)]),
  (10, 6, [(1, 6)]),
  (10, 36, [(2, 4)]),
  (10, 24, [(2, 4), (3, 6)]),
  (11, 12, [(1, 5)]),
  (12, 1, [(0, 6)])]

structure Row where
  lo : Nat
  hi : Nat
  den : Nat
  c : Nat
  i : Nat
  a : Nat
  k : Nat

def first : Row := ⟨0,9,20,1,0,5,2⟩
def middle : Row := ⟨9,12,20,6,2,2,3⟩
def last : Row := ⟨3,5,5,15,4,1,4⟩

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
  let even := tr r (plus (mono n0 0 z) (mono n0 n0 3))
  let odd := tr r (plus (mono n1 n1 z) (mono n1 (r.k-r.i+1-cut) 3))
  let option (md : Nat × Nat) :=
    let m := md.1
    let d := md.2
    let e := shift h r + cut*u + r.k*m - r.i*m - r.k*d
    let c := r.c^(nodes h-m)*r.a^(nodes h+d-m)
    tr r (mono n e c)
  let best := f.2.2.foldr (fun md prev => List.zipWith Nat.max (option md) prev)
    (List.replicate (n+1) 0)
  scale f.2.1 (mul (mul (powP even (2*h-u)) (powP odd u)) best)

def top (h : Nat) (r : Row) : Poly :=
  (if h = 4 then shapes4 else shapes6).foldr
    (fun f p => plus (upper h r f) p) (List.replicate (10*h+1) 0)

def base (h : Nat) (r : Row) : Poly :=
  let e := shift h r - r.i*(h/2)
  let c := (r.c*r.a)^(2*h+nodes h)/r.c^(h/2)
  tr r (mul (mono (4*h) e c) (binomial (3*h)))

def rate (r : Row) (x y : Nat) : Prop :=
  ∀ n : Nat, 0 < n →
    (ev x y (top 4 r) ^ 7 * ev x y (top 6 r) ^ 2)^n <
    (ev x y (base 4 r) ^ 7 * ev x y (base 6 r) ^ 2)^n

end TSP.Mix

namespace TSP.Rates
open TSP.Mix

/-- Each of the three transformed envelopes gives strict decay for every
    positive power of the seven-to-two product, including the last endpoint. -/
theorem mixture (x y : Nat) (hy : 0 < y) :
    rate first x y ∧ rate middle x y ∧ rate last x y := by
  sorry

end TSP.Rates
