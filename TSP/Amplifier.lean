module

public import TSP.Block
public import TSP.Decode

@[expose] public section

/-! Graph interfaces and the counting steps common to Theorems 2 and 7.
    Labels denote edges or ports, so reusing a label identifies its bit.
    Only the four incidences at each vertex enter the inequalities. -/
namespace TSP.Amp
open TSP.Block
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

structure Node where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

abbrev Label := Nat → Bool
def Node.ones (u : Node) (σ : Label) :=
  (σ u.a).toNat + (σ u.b).toNat + (σ u.c).toNat + (σ u.d).toNat

def mixed (n : Nat) := if n = 0 ∨ n = 4 then 0 else 1
structure Graph where
  nodes : List Node
  ports : List Nat

def Graph.even (g : Graph) (σ : Label) : Prop :=
  ∀ x ∈ g.nodes, x.ones σ % 2 = 0

def Graph.M (g : Graph) (σ : Label) :=
  total (fun x => mixed (x.ones σ)) g.nodes

def Graph.d (g : Graph) (σ : Label) :=
  total (fun x => (σ x).toNat) g.ports

def Graph.minor (g : Graph) (σ : Label) := min (g.d σ) (g.ports.length - g.d σ)

def Graph.good (g : Graph) (allBits : Bool) : Prop :=
  ∀ σ, (allBits = true ∨ g.even σ) → g.minor σ ≤ g.M σ

theorem port_link (g : Graph) (σ : Label) (ps : List Port)
    (matchBits : ps.map Port.norm = g.ports.map σ) :
    minority ps = g.minor σ := by
  have h1 : total (Port.loss false) ps = g.d σ := by
    have ht := congrArg (total Bool.toNat) matchBits
    rw [total_map, total_map] at ht
    unfold Graph.d
    rw [← ht]
    have h : Port.loss false = (fun p => p.norm.toNat) := by
      funext p
      unfold Port.loss
      cases p.norm <;> rfl
    rw [h]
  have h2 : total (Port.loss true) ps + total (Port.loss false) ps = ps.length := by
    clear h1 matchBits
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [total_cons, total_cons, List.length_cons]
      have h : Port.loss true p + Port.loss false p = 1 := by
        unfold Port.loss
        cases p.norm <;> rfl
      omega
  have hn := congrArg List.length matchBits
  simp only [List.length_map] at hn
  unfold minority Graph.minor
  omega

theorem from_graph {X : Type} (w : Wiring X) (g : Graph) (σ : X → Label)
    (allBits : Bool) (h : g.good allBits)
    (matchBits : ∀ x ∈ w.vars, (w.ports x).map Port.norm = g.ports.map (σ x))
    (par : ∀ x ∈ w.vars, allBits = true ∨ g.even (σ x)) :
    w.violations w.decode ≤ w.rawBad + total (fun x => g.M (σ x)) w.vars := by
  apply w.sound
  intro x hx
  rw [port_link g (σ x) _ (matchBits x hx)]
  exact h _ (par x hx)

/-- After complementation if necessary, a violation imposes both
    d ≥ M+1 and M ≤ k-1. This is the exponent step of (4). -/
theorem tree_witness (d M k : Nat) (violate : M < min d (2*k-d)) :
    1 ≤ d-M ∧ M+1 ≤ k := by omega

/-- The count seen at each leaf is its three stubs plus one spoke.
    The remaining center incidences are the three spokes and the port. -/
structure Star where
  i : Fin 4
  j : Fin 4
  k : Fin 4
  x : Bool
  y : Bool
  z : Bool
  p : Bool

def Star.r (s : Star) : Triples := ⟨s.i.val, s.j.val, s.k.val⟩
def Star.M (s : Star) :=
  mixed (s.i.val + s.x.toNat) + mixed (s.j.val + s.y.toNat) +
  mixed (s.k.val + s.z.toNat) + mixed (s.x.toNat+s.y.toNat+s.z.toNat+s.p.toNat)

theorem star_local (s : Star) :
    s.r.splits + s.r.c ≤ s.M ∧ s.p.toNat + s.r.splits ≤ s.M + s.r.a := by
  rcases s with ⟨i,j,k,x,y,z,p⟩
  revert i j k x y z p
  decide +kernel

def A (ss : List Star) := total (fun s => s.r.a) ss
def C (ss : List Star) := total (fun s => s.r.c) ss
def T (ss : List Star) := total (fun s => s.r.splits) ss
def M (ss : List Star) := total Star.M ss
def D (ss : List Star) := total (fun s => s.p.toNat) ss

theorem star_total (ss : List Star) :
    T ss + C ss ≤ M ss ∧ D ss + T ss ≤ M ss + A ss := by
  unfold T C M D A
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [total_cons]
    have := star_local s
    omega

theorem star_witness (ss : List Star) (k : Nat) (size : ss.length = 2*k)
    (bad : M ss < min (D ss) (ss.length - D ss)) :
    1 ≤ A ss - T ss ∧ T ss + C ss + 1 ≤ k := by
  have := star_total ss
  omega

/-- First moment without a probability library. Each failed matching
    contributes at least one witness, counted with multiplicity. -/
theorem choose {Ω : Type} (pool : List Ω) (G : Ω → Graph) (allBits : Bool)
    (allowed : Ω → Prop) (bad short : Ω → Nat)
    (failCost : ∀ ω ∈ pool, ¬ (G ω).good allBits → 1 ≤ bad ω)
    (shortCost : ∀ ω ∈ pool, ¬ allowed ω → 1 ≤ short ω)
    (firstMoment : total bad pool + total short pool < pool.length) :
    ∃ ω ∈ pool, allowed ω ∧ (G ω).good allBits := by
  classical
  apply Classical.byContradiction
  intro h
  have key : ∀ ω ∈ pool, 1 ≤ bad ω + short ω := by
    intro ω hw
    by_cases a : allowed ω
    · have ng : ¬ (G ω).good allBits := fun hg => h ⟨ω, hw, a, hg⟩
      have := failCost ω hw ng
      omega
    · have := shortCost ω hw a
      omega
  suffices pool.length ≤ total bad pool + total short pool by omega
  clear firstMoment h failCost shortCost
  induction pool with
  | nil => simp
  | cons x xs ih =>
    have h0 := key x (by simp)
    have h1 := ih (fun a ha => key a (by simp [ha]))
    rw [List.length_cons, total_cons, total_cons]
    omega
end TSP.Amp
