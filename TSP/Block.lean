module

public import TSP.Intervals

@[expose] public section

/-! Reconstruct the coefficient inputs for both random graph templates.
    No data files are opened by Lean. -/
namespace TSP.Block
open TSP.Hom TSP.Cert

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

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

theorem lowTreeExpansion :
    lowTree = List.replicate 6 0 ++ treeLowP ++ List.replicate 11 0 := by decide +kernel
theorem highTreeExpansion :
    highTree = [0] ++ treeHighP ++ [0] := by decide +kernel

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

theorem lowStarExpansion : star true = starLowP := by decide +kernel
theorem highStarExpansion : star false = starHighP := by decide +kernel

/-- Both RHS tables come from the coefficients of (1+X²)^n,
    with an integer factor and possibly a leading monomial. -/
def binomial (n : Nat) : Poly :=
  Nat.rec (motive := fun _ => Poly) [1] (fun _ q => mul q [1,0,1]) n

theorem rhsTrees :
    treeLowR = scale (10^20) (binomial 19) ++ List.replicate 18 0 ∧
    treeHighR = List.replicate 10 0 ++ scale (17^17) (binomial 19) ++ List.replicate 10 0 :=
  by decide +kernel

theorem rhsStars :
    starLowR = scale 256 (binomial 9) ++ List.replicate 10 0 ∧
    starHighR = scale (32^5) (binomial 9) := by decide +kernel

end TSP.Block
