module

public import TSP.Compressed

@[expose] public section

namespace TSP.Mix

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

set_option maxHeartbeats 160000000
set_option maxRecDepth 32000

theorem allFour : enumerate 4 = shapes4 := by decide +kernel
theorem allSix : enumerate 6 = shapes6 := by decide +kernel

end TSP.Mix
