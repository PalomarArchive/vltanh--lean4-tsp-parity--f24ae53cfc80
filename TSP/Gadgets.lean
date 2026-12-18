module

public import TSP.Budget

@[expose] public section

/-! Path covers and local costs for subcubic gadgets. -/
namespace TSP.Gadgets
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- A rail endpoint with internal degree 1 has a selected rail. -/
def selected (i : Nat) := 2-i

/-- Edge order 04, 42, 25, 56, 63, 37, 71, 06, 15.
    The two excluded five-cycles are 042560 and 637156.
    At least one external incidence excludes the closed perimeter.
    In a spanning path cover every internal degree is two except
    at the exposed ends and no complete cycle is present. -/
theorem checker_cover (a b c d e f g h i : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (_he : e ≤ 1) (hf : f ≤ 1) (hg : g ≤ 1) (_hh : h ≤ 1) (_hi : i ≤ 1)
    (d4 : a+b = 2) (d5 : c+d+i = 2) (d6 : d+e+h = 2) (d7 : f+g = 2)
    (cycleL : a+b+c+d+h < 5) (cycleR : e+f+g+i+d < 5) (exposed : c+e+h+i < 4) :
    (a+h = 1 ∧ g+i = 1 ∧ b+c = 2 ∧ e+f = 2) ∨
    (a+h = 2 ∧ g+i = 2 ∧ b+c = 1 ∧ e+f = 1) := by
  by_cases z : c = 1
  · left; omega
  · right; omega

theorem pure_of_cover (a b c d e f g h i : Nat)
    (bound : a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧ g ≤ 1 ∧ h ≤ 1 ∧ i ≤ 1)
    (inside : a+b = 2 ∧ c+d+i = 2 ∧ d+e+h = 2 ∧ f+g = 2)
    (acyclic : a+b+c+d+h < 5 ∧ e+f+g+i+d < 5 ∧ c+e+h+i < 4) :
    let ones := selected (a+h) + selected (g+i) + (2-selected (b+c)-selected (e+f))
    ones = 0 ∨ ones = 4 := by
  have H := checker_cover a b c d e f g h i (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  simp only [selected]
  omega

/-- Each isolated boundary vertex receives two units. An equality case
    has no closed component and no excess degree, so the previous
    path-cover lemma forces a pure pattern. -/
theorem checker_charge (edges rails isolated closed mix : Nat)
    (par : rails % 2 = 0) (islands : isolated ≤ closed)
    (sum : 16 ≤ 2*edges + rails + 2*isolated)
    (indicator : mix ≤ 1)
    (tight : 2*edges + rails = 16 → closed = 0 → mix = 0) :
    16 + 2*mix ≤ 2*edges + rails + 4*closed := by
  by_cases he : 2*edges + rails = 16
  · by_cases hc : closed = 0
    · have := tight he hc; omega
    · omega
  · omega

def checkerEdges : List (Nat × Nat) :=
  [(0,4),(4,2),(2,5),(5,6),(6,3),(3,7),(7,1),(0,6),(1,5)]

def equationEdges : List (Nat × Nat) :=
  [(0,1),(0,5),(1,4),(2,4),(2,5),(3,4),(3,5)]

def isPath (es : List (Nat × Nat)) : List Nat → Bool
  | [] => false
  | [_] => true
  | i :: j :: tail =>
    (es.contains (i,j) || es.contains (j,i)) && isPath es (j :: tail)

def sameSet (xs ys : List Nat) : Bool :=
  xs.length == ys.length && ys.all (fun a => xs.contains a)

def covers (es : List (Nat × Nat)) (n : Nat) (paths : List (List Nat))
    (ends : List Nat) : Bool :=
  paths.all (fun p => isPath es p && decide (2 ≤ p.length)) &&
  sameSet paths.flatten (List.range n) &&
  sameSet (paths.flatMap (fun p => [p.headD n, p.getLast?.getD n])) ends

theorem checker_paths :
    covers checkerEdges 8 [[0,4,2,5,6,3,7,1]] [0,1] = true ∧
    covers checkerEdges 8 [[2,4,0,6,5,1,7,3]] [2,3] = true := by decide +kernel

theorem equation_paths :
    covers equationEdges 6 [[0,1,4,2,5,3]] [0,3] = true ∧
    covers equationEdges 6 [[1,0,5,2,4,3]] [1,3] = true ∧
    covers equationEdges 6 [[2,4,1,0,5,3]] [2,3] = true ∧
    covers equationEdges 6 [[0,5,2],[1,4,3]] [0,1,2,3] = true := by decide +kernel

/-- Missing stem links charge separately at their common middle. -/
theorem deficit_one (h link deficit : Nat) (bit : link ≤ 1)
    (parity : deficit = 0 → (h+link)%2 = 0) :
    (if h%2 = 0 then 1 else 0) ≤ deficit + (1-link) := by
  by_cases hx : h%2 = 0 <;> simp [hx] <;> omega

theorem deficit_pair (h j a b da db : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (pa : da = 0 → (h+a)%2 = 0) (pb : db = 0 → (j+b)%2 = 0) :
    (if h%2 = 0 then 1 else 0) + (if j%2 = 0 then 1 else 0) ≤
      da + db + (2-(a+b)) := by
  have := deficit_one h a da ha pa
  have := deficit_one j b db hb pb
  omega
end TSP.Gadgets
