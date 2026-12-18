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
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Parity pairings and metric TSP

A socket pairing joins two banks of stars. Every labeling pays at least its
minority port count in mixed vertices. The pairing can be connected and
admit only small disjoint packings of closed trails and islands.
The signed versions give a flow gap, a reduction from regular XOR and
a cost comparison. For every rational factor in [1, 81/80), the resulting
integer metric separates the promises for Hamiltonian cycles and paths
between prescribed endpoints. The source hardness theorem is external.

For the mixed blocks, the real rate bounds count boundary strings by
their best even completions. The matching theorem gives the minority
and packing inequalities together. The ceiling applies to the rate test
with common weights. The mixed bill charges for each mixed vertex and
each failed row. The XOR gap for this objective omits the extra cost
of connecting the pieces into a tour.
-/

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

section
variable {k n : ℕ}

/-- Each side has k disjoint stars. For star i the three sorts of edges
    are its port, the three spokes, and the three stubs at each leaf. -/
structure Side (k : ℕ) where
  port : Fin k → Bool
  spoke : Fin k → Triple
  stub : Bank k

def mixed (b : Bool) (t : Triple) : ℕ :=
  if ∀ i, t i = b then 0 else 1

def cost (p : Bool) (a : Triple) (s : Bits) : ℕ :=
  mixed p a + ∑ i, mixed (a i) (s i)
def M (a : Side k) := ∑ i, cost (a.port i) (a.spoke i) (a.stub i)
def D (a : Side k) := ∑ i, (a.port i).toNat

/-- The matching is a bijection from left to right stubs, so endpoints
    are always distinct. A labeling has the same bit at both ends. -/
def Good (π : Pairing k) := ∀ a b : Side k, agrees π a.stub b.stub →
    min (D a + D b) (2*k - (D a + D b)) ≤ M a + M b

/-- Connectivity via the zero-boundary criterion for vertex cuts.
    Constancy at each vertex equates all four incidence bits. -/
def uniform (a : Side k) (v : Bool) :=
  ∀ i, a.port i = v ∧ (∀ j, a.spoke i j = v) ∧ ∀ j l, a.stub i j l = v
def Connected (π : Pairing k) := ∀ a b : Side k, agrees π a.stub b.stub →
    M a + M b = 0 → ∃ v, uniform a v ∧ uniform b v

/-- An occurrence in a closed trail is specified by a star index and
    two of its nine sockets. The two sides alternate. -/
abbrev Visit (k : ℕ) := Fin k × (I × I) × (I × I)
abbrev Route (k n : ℕ) := Fin n → Visit k × Visit k

def advance (i : Fin n) : Fin n := ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def left (r : Route k n) (j : Fin n × Bool) : Stub k :=
  let v := (r j.1).1
  (v.1, if j.2 then v.2.2 else v.2.1)

def right (r : Route k n) (j : Fin n × Bool) : Stub k :=
  if j.2 then ((r j.1).2.1, (r j.1).2.2.1)
  else ((r (advance j.1)).2.1, (r (advance j.1)).2.2.2)

/-- Equality of all matched incidences and no reuse of a matching edge.
    Repeated visits to a star are allowed. -/
def Live (π : Pairing k) (r : Route k n) : Prop :=
  Function.Injective (left r) ∧ ∀ j, π (left r j) = right r j

abbrev Trail (k : ℕ) := Σ n : ℕ, Route k n
def edges (p : Trail k) : Finset (Stub k) := univ.image (left p.2)

/-- Bound edge-disjoint closed trails after contracting each star. The left
    socket identifies its matching edge. A trail uses at least two edges. -/
def Sparse (π : Pairing k) (B : ℕ) :=
  ∀ P : Finset (Trail k), (∀ p ∈ P, 0 < p.1 ∧ Live π p.2) →
    (P : Set (Trail k)).PairwiseDisjoint edges → B * P.card ≤ k


variable {m L r : ℕ}

def count3 (t : Triple) : ℕ := (t 0).toNat + (t 1).toNat + (t 2).toNat
def ones (s : Bits) := ∑ i, count3 (s i)
def weight {k : ℕ} (s : Bank k) := ∑ i, ones (s i)

def support (s : Bank k) : Finset (Stub k) := univ.filter (fun e => readBit s e)

def Balanced (a : Side k) :=
  (∀ i, (a.port i).toNat + count3 (a.spoke i) = 2) ∧
  (∀ i j, (a.spoke i j).toNat + count3 (a.stub i j) = 2) ∧
  2 * D a = k

/-- Ports are indexed by bank and center. A balanced formula bijectively
    numbers the k occurrences of each variable with each polarity.
    Literal (x,p) is true iff the value of x equals p. -/
abbrev Port (k : ℕ) := Bool × Fin k
abbrev Formula (m n k : ℕ) := (Fin m × I) ≃ (Fin n × Port k)
abbrev Label (k : ℕ) := Bool → Side k
def atPort (a : Label k) (q : Port k) : Bool := (a q.1).port q.2
def Coherent (π : Pairing k) (a : Label k) := agrees π (a true).stub (a false).stub
def Mixed (a : Label k) := M (a true) + M (a false)

structure Template (k : ℕ) where
  π : Pairing k
  signs : Label k
  slots : Equiv.Perm (Port k)
  common : Coherent π signs
  balanced : ∀ b, Balanced (signs b)
  polarity : ∀ q, atPort signs (slots q) = q.1

def lit (F : Formula m n k) (v : Fin n → Bool) (p : Fin m × I) : Bool :=
  decide (v (F p).1 = (F p).2.1)
def bad (t : Triple) : ℕ := if count3 t % 2 = 0 then 1 else 0
def score (z : Fin m × I → Bool) := ∑ i, bad (fun j => z (i,j))
def violations (F : Formula m n k) (v : Fin n → Bool) := score (lit F v)

def singles (T : Template k) (F : Formula m n k) (a : Fin n → Label k)
    (p : Fin m × I) : Bool :=
  decide (atPort (a (F p).1) (T.slots (F p).2) = (F p).2.1)

/-- A nonempty group of matched edges with no star of degree one.
    No ordering, connectivity or evenness assumption is needed. -/
def Dense (s : Bank k) : Prop := ∀ i, ones (s i) ≠ 1
def Island (π : Pairing k) (a : Bank k × Bank k) : Prop :=
  agrees π a.1 a.2 ∧ 0 < weight a.1 ∧ Dense a.1 ∧ Dense a.2
def Thin (π : Pairing k) (B : ℕ) : Prop :=
  ∀ P : Finset (Bank k × Bank k), (∀ a ∈ P, Island π a) →
    (P : Set (Bank k × Bank k)).PairwiseDisjoint (fun a => support a.1) → B * P.card ≤ k

abbrev V (k : ℕ) := Bool × Fin k × Option I
abbrev Region (k : ℕ) := Finset (V k)
def c (b : Bool) (i : Fin k) : V k := (b,i,none)
def leaf (b : Bool) (e : Stub k) : V k := (b,e.1,some e.2.1)
def first (a : Label k) (v : V k) :=
  match v.2.2 with
  | none => (a v.1).port v.2.1
  | some j => (a v.1).spoke v.2.1 j
def rest (a : Label k) (v : V k) :=
  match v.2.2 with
  | none => (a v.1).spoke v.2.1
  | some j => (a v.1).stub v.2.1 j
def mark (x y : Bool) := decide (x = y)
def rail (T : Template k) (a : Label k) (b : Bool) (e : Stub k) :=
  mark (readBit (T.signs b).stub e) (readBit (a b).stub e)

/-- Single-rail incidence counts at the positive and negative checkers. -/
def uses (s : Bool) (t : Triple) (p : Bool) (u : Triple) (b : Bool) : ℕ :=
  ((s == b) && (p == b)).toNat + count3 (fun j => (t j == b) && (u j == b))

def loadAt (T : Template k) (a : Label k) (v : V k) (b : Bool) :=
  uses (first T.signs v) (rest T.signs v) (first a v) (rest a v) b

abbrev Link (k : ℕ) := Port k ⊕ (Bool × Fin k × I) ⊕ Stub k
def src : Link k → V k
  | .inl (b,i) => c b i
  | .inr (.inl (b,i,_)) => c b i
  | .inr (.inr e) => leaf true e
def dst (T : Template k) : Link k → Option (V k)
  | .inl _ => none
  | .inr (.inl (b,i,j)) => some (b,i,some j)
  | .inr (.inr e) => some (leaf false (T.π e))
def chosen (T : Template k) (a : Label k) : Link k → Prop
  | .inl (b,i) => (T.signs b).port i = (a b).port i
  | .inr (.inl (b,i,j)) => (T.signs b).spoke i j = (a b).spoke i j
  | .inr (.inr e) => rail T a true e = true

end
section
variable {L k m n : ℕ}

/-- A subdivided path with L links. Interior degrees are even exactly
    when adjacent link multiplicities have the same parity. Omitting two
    links disconnects the intervening nonempty set of private vertices. -/
structure Chain (L : ℕ) where
  mult : Fin L → ℕ
  bit : ℕ
  small : bit ≤ 1
  same : ∀ i, mult i % 2 = bit
  gap : ∀ i j, mult i = 0 → mult j = 0 → i = j

def Whole (p : Chain L) := ∀ i, 0 < p.mult i
def lengthPaid (p : Chain L) := ∑ i, p.mult i

/-- Doubling a rail does not change parity. There is no upper bound
    on the number of extra pairs or the chain multiplicities. -/
structure Flow (n m k L : ℕ) where
  bits : Fin n → Label k
  extra : Fin n → Link k → ℕ
  check : Fin n → V k → Bool → Chain L
  arm : Fin m × I → Chain L
  stem : Fin m → Chain L

def doubles (w : Flow n m k L) (x : Fin n) := univ.filter fun e => 0 < w.extra x e

/-- Even degrees at checker nodes, literals and equation centers. The
    remaining vertex is the common hub, whose degree is then even by parity. -/
def EvenFlow (T : Template k) (F : Formula m n k) (w : Flow n m k L) :=
  (∀ x, Coherent T.π (w.bits x)) ∧
  (∀ x v b, ((w.check x v true).bit + (w.check x v false).bit +
     loadAt T (w.bits x) v b) % 2 = 0) ∧
  (∀ p, (w.arm p).bit = (singles T F w.bits p).toNat) ∧
  (∀ i, (w.stem i).bit = (∑ j, (w.arm (i,j)).bit) % 2)

structure Cut (n m k : ℕ) where
  node : Fin n → V k → Bool → Bool
  literal : Fin m × I → Bool
  center : Fin m → Bool

def polarityAt (T : Template k) : Link k → Bool
  | .inl (b,i) => (T.signs b).port i
  | .inr (.inl (b,i,j)) => (T.signs b).spoke i j
  | .inr (.inr e) => readBit (T.signs true).stub e

def across (T : Template k) (F : Formula m n k) (z : Cut n m k) (x : Fin n) :
    Link k → Bool
  | .inl q => z.literal (F.symm (x,T.slots.symm q))
  | .inr (.inl (b,i,j)) => z.node x (b,i,some j) ((T.signs b).spoke i j)
  | .inr (.inr e) => z.node x (leaf false (T.π e)) (readBit (T.signs true).stub e)

/-- The hub has color false. A path with a gap has two pieces attached
    to its endpoints and so imposes no equality on them. -/
def NoCrossing (T : Template k) (F : Formula m n k) (w : Flow n m k L) (z : Cut n m k) :=
  (∀ x v b, Whole (w.check x v b) → z.node x v true = z.node x v false) ∧
  (∀ p, Whole (w.arm p) → z.literal p = z.center p.1) ∧
  (∀ i, Whole (w.stem i) → z.center i = false) ∧
  (∀ x e, chosen T (w.bits x) e ∨ 0 < w.extra x e →
    z.node x (src e) (polarityAt T e) = across T F z x e)

def Spanning (T : Template k) (F : Formula m n k) (w : Flow n m k L) :=
  ∀ z : Cut n m k, NoCrossing T F w z →
    (∀ x v b, z.node x v b = false) ∧ (∀ p, z.literal p = false) ∧ ∀ i, z.center i = false

/-- Integer weights. A checker link or stem link costs two and an arm
    link one. Each rail costs 2L. A single pays L at each endpoint. -/
def checkerCost (T : Template k) (w : Flow n m k L) (x : Fin n) (v : V k) :=
  2*(lengthPaid (w.check x v true) + lengthPaid (w.check x v false)) +
    L*(loadAt T (w.bits x) v true + loadAt T (w.bits x) v false)

def rowCost (T : Template k) (F : Formula m n k) (w : Flow n m k L) (i : Fin m) :=
  (∑ j, lengthPaid (w.arm (i,j))) + 2*lengthPaid (w.stem i) +
    L * count3 (fun j => singles T F w.bits (i,j))

def networkCost (T : Template k) (F : Formula m n k) (w : Flow n m k L) :=
  (∑ x, ((∑ v, checkerCost T w x v) + 4*L * ∑ e, w.extra x e)) +
    ∑ i, rowCost T F w i

end
section
variable {k m n r : ℕ}

def Yes (r : ℕ) (F : Formula m n k) :=
  ∃ d, r * violations F d ≤ m
def No (r : ℕ) (F : Formula m n k) :=
  ∀ d, r*m ≤ 2*r*violations F d + 2*m

def Gap (T : Template k) (r : ℕ) :=
  ∀ {m n : ℕ} (F : Formula m n k),
    (Yes r F → ∃ w : Flow n m k r, EvenFlow T F w ∧ Spanning T F w ∧
      networkCost T F w ≤ (80*r+8)*m) ∧
    (No r F → ∀ w : Flow n m k r, EvenFlow T F w → Spanning T F w →
      81*r*m ≤ networkCost T F w + 108*m)

end
section
variable {m n D t : ℕ}

/-- A labelled occurrence bijection and one target bit per row. -/
structure XOR (m n D : ℕ) where
  occ : (Fin m × I) ≃ (Fin n × Fin D)
  rhs : Fin m → Bool

def miss (b : Bool) (u : Triple) : ℕ := if count3 u % 2 = b.toNat then 0 else 1
def errors (A : XOR m n D) (d : Fin n → Bool) :=
  ∑ i, miss (A.rhs i) (fun j => d (A.occ (i,j)).1)

abbrev Copies (m t : ℕ) := Fin m × Fin t × Bool × Bool
def locate (m t : ℕ) : Fin (4*t*m) ≃ Copies m t :=
  let tag : Fin 4 ≃ Bool × Bool :=
    (finProdFinEquiv (m:=2) (n:=2)).symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)
  (finCongr (show 4*t*m = m*(t*4) by ring)).trans (finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv.symm.trans
      (Equiv.prodCongr (Equiv.refl _) tag))))
def locateSlot (D t : ℕ) : Fin D × Fin t × Bool ≃ Fin (2*(t*D)) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans
    finProdFinEquiv)).trans (finProdFinEquiv.trans (finCongr (show D*(t*2) = 2*(t*D) by ring)))

def pattern (b x y : Bool) (j : I) :=
  if j = 0 then x else if j = 1 then y else b ^^ x ^^ y
def leftOver (x y : Bool) (j : I) := if j = 0 then y else x

theorem patterns : ∀ (b x y z w : Bool) (j : I),
    pattern b x y j = pattern b z w j → leftOver x y j = leftOver z w j →
    x = z ∧ y = w := by
  intro b x y z w j
  by_cases h : j = 0
  · simp [leftOver,pattern,h]
    tauto
  by_cases d : j = 1
  · simp [leftOver,pattern,d]
    tauto
  simp only [leftOver,pattern,h,d,↓reduceIte]
  intro t e
  subst z
  exact ⟨rfl,by cases b <;> cases x <;> cases y <;> cases w <;> first | rfl | contradiction⟩

def wire (A : XOR m n D) (t : ℕ) (p : Fin (4*t*m) × I) :
    Fin n × Port (2*(t*D)) :=
  let q := locate m t p.1
  let x := A.occ (q.1,p.2)
  (x.1,pattern (A.rhs q.1) q.2.2.1 q.2.2.2 p.2,
    locateSlot D t (x.2,q.2.1,leftOver q.2.2.1 q.2.2.2 p.2))

theorem wire_injective (A : XOR m n D) (t : ℕ) : Function.Injective (wire A t) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ h
  unfold wire at h
  obtain ⟨e1,h2⟩ := Prod.mk.inj h
  obtain ⟨hp,h3⟩ := Prod.mk.inj h2
  obtain ⟨e2,h4⟩ := Prod.mk.inj ((locateSlot D t).injective h3)
  obtain ⟨et,ho⟩ := Prod.mk.inj h4
  obtain ⟨ef,rfl⟩ := Prod.mk.inj (A.occ.injective (Prod.ext e1 e2))
  rw [ef] at hp
  obtain ⟨a,b⟩ := patterns _ _ _ _ _ _ hp ho
  exact Prod.ext ((locate m t).injective (Prod.ext ef (Prod.ext et (Prod.ext a b)))) rfl

def balanceXOR (A : XOR m n D) (t : ℕ) : Formula (4*t*m) n (2*(t*D)) :=
  Equiv.ofBijective (wire A t) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨wire_injective A t,by
    have h := Fintype.card_congr A.occ
    simp only [I,Port,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at *
    nlinarith [congrArg (fun z => 4*t*z) h]⟩)


end
end Star

namespace Journey
section
variable {X E : Type}

structure Net (X E : Type) where
  a : E → X
  b : E → X
  w : E → ℕ
  pos : ∀ e, 0 < w e

def Metric (d : X → X → ℕ) : Prop :=
  (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z)

def Tour (root : X) (l : List X) :=
  l.Nodup ∧ root ∉ l ∧ ∀ x, x = root ∨ x ∈ l

def fare (d : X → X → ℕ) (x : X) : List X → X → ℕ
  | [], y => d x y
  | v :: l, y => d x v + fare d v l y

variable [DecidableEq X] [Fintype E]

/-- One table entry. Consider the previous value and each orientation
    of every edge. Nonincident edges preserve the previous value. -/
def offer (G : Net X E) (D : X → X → ℕ) (x y : X) : Option (E × Bool) → ℕ
  | none => D x y
  | some (e,true) => if x = G.a e then G.w e + D (G.b e) y else D x y
  | some (e,false) => if x = G.b e then G.w e + D (G.a e) y else D x y

def distTable (G : Net X E) (cap : ℕ) : ℕ → X → X → ℕ
  | 0, x, y => if x = y then 0 else cap
  | t+1, x, y => univ.inf' ⟨none,mem_univ _⟩ (offer G (distTable G cap t) x y)

def matrix (G : Net X E) (cap : ℕ) := distTable G cap cap

end
variable {X R B : Type} {l : ℕ}

structure Mesh (X R B : Type) where
  rail : Net X R
  path : Net X B

abbrev Site (X B : Type) (l : ℕ) := X ⊕ (B × Fin l)
abbrev Segment (R B : Type) (l : ℕ) := R ⊕ (B × Fin (l+1))

def before (u : X) (b : B) (i : Fin (l+1)) : Site X B l :=
  Fin.cases (motive:=fun _ => Site X B l) (.inl u) (fun j => .inr (b,j)) i
def after (v : X) (b : B) (i : Fin (l+1)) : Site X B l :=
  Fin.lastCases (motive:=fun _ => Site X B l) (.inl v) (fun j => .inr (b,j)) i

def subdivide (M : Mesh X R B) (l : ℕ) : Net (Site X B l) (Segment R B l) where
  a := Sum.elim (fun e => .inl (M.rail.a e)) (fun p => before (M.path.a p.1) p.1 p.2)
  b := Sum.elim (fun e => .inl (M.rail.b e)) (fun p => after (M.path.b p.1) p.1 p.2)
  w := Sum.elim M.rail.w (fun p => M.path.w p.1)
  pos := by rintro (e|⟨b,i⟩); exact M.rail.pos e; exact M.path.pos b

end Journey
namespace Star
open Journey
set_option synthInstance.maxSize 2048
section
variable {k n m l D : ℕ}

abbrev Rails (n k : ℕ) := Fin n × Link k
abbrev Bundle (n m k : ℕ) := (Fin n × V k × Bool) ⊕ (Fin m × I) ⊕ Fin m
abbrev Joint (n m k : ℕ) := Option (Bundle n m k)
abbrev City (n m k l : ℕ) := Site (Joint n m k) (Bundle n m k) l
abbrev Road (n m k l : ℕ) := Segment (Rails n k) (Bundle n m k) l

def node (x : Fin n) (v : V k) (b : Bool) : Joint n m k := some (.inl (x,v,b))
def literal (p : Fin m × I) : Joint n m k := some (.inr (.inl p))
def center (i : Fin m) : Joint n m k := some (.inr (.inr i))
def hubCity (n m k l : ℕ) : City n m k l := .inl none
def far (T : Template k) (F : Formula m n k) (x : Fin n) : Link k → Joint n m k
  | .inl q => literal (F.symm (x,T.slots.symm q))
  | .inr (.inl (b,i,j)) => node x (b,i,some j) ((T.signs b).spoke i j)
  | .inr (.inr e) => node x (leaf false (T.π e)) (readBit (T.signs true).stub e)
def pathStart : Bundle n m k → Joint n m k
  | .inl (x,v,_) => node x v true
  | .inr (.inl p) => literal p
  | .inr (.inr i) => center i
def pathEnd : Bundle n m k → Joint n m k
  | .inl (x,v,_) => node x v false
  | .inr (.inl p) => center p.1
  | .inr (.inr _) => none
def pathWeight : Bundle n m k → ℕ
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem positive_weight (p : Bundle n m k) : 0 < pathWeight p := by
  rcases p with p|q|i <;> exact Nat.zero_lt_succ _

def frame (T : Template k) (F : Formula m n k) (l : ℕ) :
    Mesh (Joint n m k) (Rails n k) (Bundle n m k) where
  rail := ⟨fun e => node e.1 (src e.2) (polarityAt T e.2),
    fun e => far T F e.1 e.2,fun _ => 2*(l+1), fun _ => Nat.mul_pos (Nat.zero_lt_succ 1) (Nat.zero_lt_succ l)⟩
  path := ⟨pathStart,pathEnd,pathWeight,positive_weight⟩

def graph (T : Template k) (F : Formula m n k) (l : ℕ) :
    Net (City n m k l) (Road n m k l) := subdivide (frame T F l) l

def rounds (m r : ℕ) := (82*r+6)*m
def output (T : Template k) (F : Formula m n k) (l : ℕ) :=
  matrix (graph T F l) (rounds m (l+1))

def offers (n m k l : ℕ) := rounds m (l+1) * (Fintype.card (City n m k l))^2 *
    (1+2*Fintype.card (Road n m k l))

/-- Explicit output of the metric reduction. Rows of A are unsigned
    three-variable parity equations with arbitrary right-hand sides.
    A tour lists every city other than the starting hub exactly once. -/
def MetricGap (l t : ℕ) (T : Template (2*(t*D))) :=
  ∀ {m n : ℕ} (A : XOR m n D),
  let r := l+1
  let M := 4*t*m
  let k := 2*(t*D)
  let d := output T (balanceXOR A t) l
  let root := hubCity n M k l
  Metric d ∧ Fintype.card (City n M k l) = 1 + 28*r*M ∧
  2*Fintype.card (Road n M k l) = (51+56*r)*M ∧
  offers n M k l ≤ (82*r+6)*(1+28*r)^2*(52+56*r)*(M+1)^4 ∧
  ((∃ x, r * errors A x ≤ m) →
    ∃ order, Tour root order ∧ fare d root order root ≤ (80*r+8)*M) ∧
  ((∀ x, r*m ≤ 2*r*errors A x + 2*m) →
    ∀ order, Tour root order → 81*r*M ≤ fare d root order root + 108*M)

/-- One comparison decides the promised cases using any tour whose cost
    satisfies the stated multiplicative guarantee. -/
def Decides (p q l t : ℕ) (T : Template (2*(t*D))) :=
  ∀ {m n : ℕ}, 0 < m → ∀ A : XOR m n D,
  let r := l+1
  let M := 4*t*m
  let k := 2*(t*D)
  let d := output T (balanceXOR A t) l
  let root := hubCity n M k l
  ∀ order, Tour root order →
    (∀ u, Tour root u → q * fare d root order root ≤ p * fare d root u root) →
    ((∃ x, r*errors A x ≤ m) → q * fare d root order root ≤ p * ((80*r+8)*M)) ∧
    ((∀ x, r*m ≤ 2*r*errors A x + 2*m) → p * ((80*r+8)*M) < q * fare d root order root)

/-- The constants are chosen before the instance. The source occurrence
    count may be any positive integer and repetition can be arbitrarily large. -/
def Reduction (p q : ℕ) :=
  ∃ l : ℕ, 3 ≤ l+1 ∧ p*(80*(l+1)+8) + 108*q < q*(81*(l+1)) ∧
    ∀ D : ℕ, 0 < D → ∃ K : ℕ, ∀ t ≥ K, 0 < t ∧
      ∃ T : Template (2*(t*D)), MetricGap (D:=D) l t T ∧ Decides (D:=D) p q l t T

end
end Star

noncomputable section
namespace Journey
variable {X : Type}

/-- The extra city is a copy of the root at distance one from it. -/
def terminal (d : X → X → ℕ) (root : X) : Option X → Option X → ℕ
  | none, none => 0
  | none, some y => max 1 (d root y)
  | some x, none => max 1 (d x root)
  | some x, some y => d x y

/-- The order lists the interior cities of a Hamiltonian path from s to t. -/
def Path (s t : X) (order : List X) : Prop :=
  s ≠ t ∧ order.Nodup ∧ s ∉ order ∧ t ∉ order ∧
    ∀ x, x = s ∨ x = t ∨ x ∈ order

def PathGap (p q r M : ℕ) (yes no : Prop) (d : X → X → ℕ) (s t : X) : Prop :=
  Metric d ∧
  (yes → ∃ o, Path s t o ∧ fare d s o t ≤ (80*r+8)*M) ∧
  (no → ∀ o, Path s t o → 81*r*M ≤ fare d s o t + 108*M) ∧
  ∀ o, Path s t o →
    (∀ u, Path s t u → q * fare d s o t ≤ p * fare d s u t) →
    (yes → q * fare d s o t ≤ p * ((80*r+8)*M)) ∧
    (no → p * ((80*r+8)*M) < q * fare d s o t)
end Journey

namespace Star
open Journey
set_option synthInstance.maxSize 2048

/-- The same template gives both metric reductions. A nonempty input
    ensures that a tour visits a city distinct from the hub. -/
def PathReduction (p q : ℕ) : Prop :=
  ∃ l : ℕ, 3 ≤ l+1 ∧ p*(80*(l+1)+8) + 108*q < q*(81*(l+1)) ∧
    ∀ D : ℕ, 0 < D → ∃ K : ℕ, ∀ t ≥ K, 0 < t ∧
      ∃ T : Template (2*(t*D)), MetricGap (D:=D) l t T ∧ Decides (D:=D) p q l t T ∧
      ∀ {m n : ℕ}, 0 < m → ∀ A : XOR m n D,
        let r := l+1
        let M := 4*t*m
        let k := 2*(t*D)
        let d := output T (balanceXOR A t) l
        let root := hubCity n M k l
        Fintype.card (Option (City n M k l)) = 2 + 28*r*M ∧
        PathGap p q r M (∃ x, r*errors A x ≤ m) (∀ x, r*m ≤ 2*r*errors A x + 2*m)
          (terminal d root) (some root) none
end Star

end

namespace TSP.Mix
attribute [local instance high] Zero.ofOfNat0 instPowNat

abbrev Profile := Nat × Nat × List (Nat × Nat)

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

end TSP.Mix

noncomputable section
namespace TSP.Barrier
open TSP.Mix
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

/-- The unscaled rate on the profiles from the ordered enumeration. -/
def maximum (z v : ℝ) (l : List MD) :=
  l.foldr (fun md t => max (z^md.1*v^md.2) t) 0

def count (h : ℕ) (x z v : ℝ) (l : List Profile) :=
  l.foldr (fun a t => a.2.1 * (1+3*x^2*z)^(2*h-a.1) * (x^3+3*x*z)^a.1 *
    maximum z v a.2.2 + t) 0

def R (x : ℝ) (h : ℕ) (z v : ℝ) :=
  count h x z v (enumerate h) / ((1+x^2)^(3*h)*(z*v)^(h/2))

def limit (a c : ℕ) : ℝ :=
  1 + 1 / (2*(4+9*(13*(a:ℝ)+20*c)/(4*a+6*c)))

end TSP.Barrier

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

namespace Dense

abbrev Stub (k : ℕ) := Fin k × Fin 17052
abbrev Bank (k : ℕ) := Stub k → Bool
abbrev Pairing (k : ℕ) := Equiv.Perm (Stub k)
variable {k : ℕ}

def agrees (π : Pairing k) (s t : Bank k) := ∀ e, s e = t (π e)
def support (s : Bank k) := univ.filter fun e => s e
def weight (s : Bank k) := (support s).card

def degree (s : Bank k) (i : Fin k) := (univ.filter fun j => s (i,j)).card

/-- A nonempty set of matching edges with no group of degree one. -/
def Island (π : Pairing k) (a : Bank k × Bank k) : Prop :=
  agrees π a.1 a.2 ∧ 0 < weight a.1 ∧
    (∀ i, degree a.1 i ≠ 1) ∧ ∀ i, degree a.2 i ≠ 1

def Thin (π : Pairing k) (B : ℕ) : Prop :=
  ∀ P : Finset (Bank k × Bank k), (∀ a ∈ P, Island π a) →
    (P : Set (Bank k × Bank k)).PairwiseDisjoint (fun a => support a.1) → B * P.card ≤ k

abbrev Column := Fin 499 ⊕ Fin 141
def arms : Column → ℕ := Sum.elim (fun _ => 4) (fun _ => 6)

abbrev Index (k : ℕ) := Fin k × Column
abbrev Pins (i : Column) := Fin (arms i) × Bool × Fin 3

/-- A fixed numbering of the sockets of a group, independent of the matching. -/
def socket : (Σ i : Column, Pins i) ≃ Fin 17052 := Fintype.equivOfCardEq (by
  have pins (i : Column) : Fintype.card (Pins i) = arms i * 6 := by simp [Pins]
  rw [Fintype.card_sigma]
  simp_rw [pins]
  rw [Fintype.sum_sum_type]
  simp [arms])

variable {k : ℕ}

def position (k : ℕ) : (Σ i : Index k, Pins i.2) ≃ Stub k where
  toFun a := (a.1.1, socket ⟨a.1.2, a.2⟩)
  invFun a := ⟨(a.1, (socket.symm a.2).1), (socket.symm a.2).2⟩
  left_inv := by
    rintro ⟨⟨g,i⟩,p⟩
    exact congrArg (fun z : Σ i : Column, Pins i => (⟨(g,z.1),z.2⟩ : Σ i : Index k, Pins i.2))
      (socket.symm_apply_apply ⟨i,p⟩)
  right_inv := by rintro ⟨g,e⟩; simp

def unpack (k : ℕ) : Bank k ≃ ((i : Index k) → Block.Bits (arms i.2)) :=
  ((Equiv.arrowCongr (position k).symm (Equiv.refl Bool)).trans
    (Equiv.piCurry fun (i : Index k) (_ : Pins i.2) => Bool)).trans
      (Equiv.piCongrRight fun _ =>
        (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.curry _ _ _))

/-- A completion chooses an even hub mask independently in each block. -/
abbrev Masks (k : ℕ) := (i : Index k) → {e : List ℕ // e ∈ Block.masks (arms i.2)}

def mixed (s : Bank k) (e : Masks k) :=
  ∑ i, Block.mixed (unpack k s i) (e i).val

def ports (s : Bank k) (e : Masks k) :=
  ∑ i, Block.ports (unpack k s i) (e i).val

def Good (π : Pairing k) : Prop :=
  ∀ s t : Bank k, agrees π s t → ∀ e f : Masks k,
    let d := ports s e + ports t f
    min d (5684*k-d) ≤ mixed s e + mixed t f

end Dense
end

namespace Star
variable {k m n r : ℕ}

/-- For every reciprocal packing tolerance the inequality holds for
    all labelings on one connected graph at every sufficiently large size. -/
theorem arbitrarilyLarge (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∃ π : Pairing k,
    Good π ∧ Connected π ∧ Sparse π B ∧ Thin π B := by
  sorry

theorem unboundedGap (p q : ℕ) (_hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    ∃ r : ℕ, 3 ≤ r ∧ p*(80*r+8) + 108*q < q*(81*r) ∧
      ∃ K : ℕ, ∀ l ≥ K, ∃ T : Template (2*l),
        Good T.π ∧ Connected T.π ∧ Sparse T.π r ∧ Thin T.π r ∧ Gap T r := by
  sorry

theorem xorGap (p q : ℕ) (hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    ∃ r : ℕ, 3 ≤ r ∧ p*(80*r+8) + 108*q < q*(81*r) ∧
    ∀ D : ℕ, 0 < D → ∃ t : ℕ, 0 < t ∧ ∃ T : Template (2*(t*D)),
    ∀ {m n : ℕ} (A : XOR m n D),
      (∀ d, violations (balanceXOR A t) d = 4*t*errors A d) ∧
      ((∃ d, r*errors A d ≤ m) → ∃ w : Flow n (4*t*m) (2*(t*D)) r,
        EvenFlow T (balanceXOR A t) w ∧ Spanning T (balanceXOR A t) w ∧
        networkCost T (balanceXOR A t) w ≤ (80*r+8)*(4*t*m)) ∧
      ((∀ d, r*m ≤ 2*r*errors A d + 2*m) → ∀ w : Flow n (4*t*m) (2*(t*D)) r,
        EvenFlow T (balanceXOR A t) w → Spanning T (balanceXOR A t) w →
        81*r*(4*t*m) ≤ networkCost T (balanceXOR A t) w + 108*(4*t*m)) := by
  sorry

theorem compareCost {T : Template k} {p q : ℕ} (_hq : 0 < q)
    (sep : p*(80*r+8) + 108*q < q*(81*r)) (gap : Gap T r)
    (hm : 0 < m) (F : Formula m n k) (w : Flow n m k r)
    (he : EvenFlow T F w) (hs : Spanning T F w)
    (approx : ∀ u : Flow n m k r, EvenFlow T F u → Spanning T F u →
      q * networkCost T F w ≤ p * networkCost T F u) :
    (Yes r F → q * networkCost T F w ≤ p * ((80*r+8)*m)) ∧
    (No r F → p * ((80*r+8)*m) < q * networkCost T F w) := by
  sorry

theorem metricTSP (p q : ℕ) (hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    Reduction p q := by
  sorry

theorem ratio99 : Reduction 99 98 := by
  sorry

theorem pathTSP (p q : ℕ) (hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    PathReduction p q := by
  sorry
end Star

namespace TSP.Barrier
theorem realDecay {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ z v : ℝ, 0 < z ∧ 1 ≤ v ∧ z*v ≤ 1 ∧ z ≤ x^2 ∧
      R x 4 z v ^ 499 * R x 6 z v ^ 141 ≤ 1 - x^2/100000 := by
  sorry

theorem strictBounds {z v : ℝ} (hz : 0 < z) (hv : 0 < v) :
    1 < R (79/80) 4 z v ∧ 1 < R (79/80) 4 z v ^ 85 * R (79/80) 6 z v ^ 24 := by
  sorry

theorem commonCeiling {z v : ℝ} (hz : 0 < z) (hv : 0 < v)
    {a c : ℕ} (h : 0 < a+c)
    (test : R (79/80) 4 z v ^ a * R (79/80) 6 z v ^ c ≤ 1) :
    24*a < 85*c ∧ limit a c < 16443/16201 := by
  sorry
end TSP.Barrier

namespace Dense
theorem mixedGraph (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∃ π : Pairing k, Good π ∧ Thin π B := by
  sorry
end Dense

noncomputable section
open Finset
namespace Dense.Bill
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2048

variable {k h M m n a D : ℕ} {π : Pairing k}

/-- An actual port is specified by its bank, group, block and arm. -/
abbrev Port (k : ℕ) := Bool × (Σ i : Index k, Fin (arms i.2))

structure Label (π : Pairing k) where
  bank : Bool → Bank k
  mask : Bool → Masks k
  valid : agrees π (bank true) (bank false)

def totals (s : Block.Bits h) (e : List ℕ) := List.zipWith Nat.add (Block.counts s) e

def bit (s : Block.Bits h) (e : List ℕ) (j : Fin h) :=
  decide ((totals s e).getD j.val 0 % 2 = 1)

def read (w : Label π) (u : Port k) :=
  bit (unpack k (w.bank u.1) u.2.1) (w.mask u.1 u.2.1).val u.2.2

def charge (w : Label π) :=
  mixed (w.bank true) (w.mask true) + mixed (w.bank false) (w.mask false)

def majority (w : Label π) := decide (2842*k < ∑ u, (read w u).toNat)

def selected (F : Star.Formula M n a) (W : Star.Port a ≃ Port k) (w : Fin n → Label π)
    (p : Fin M × Star.I) := decide (read (w (F p).1) (W (F p).2) = (F p).2.1)

def base (k n M : ℕ) := 6 * (18614*k*n) + 8*M

/-- Charge each mixed vertex and each failed raw row in half-units. -/
def cost (F : Star.Formula M n a) (W : Star.Port a ≃ Port k) (w : Fin n → Label π) :=
  base k n M + 2 * ((∑ x, charge (w x)) + Star.score (selected F W w))

def constant (π : Pairing k) (b : Bool) : Label π where
  bank _ _ := b
  mask _ i := ⟨List.replicate (arms i.2) b.toNat, by
    have t : ∀ u : Bool, List.replicate (arms i.2) u.toNat ∈ Block.masks (arms i.2) := by
      cases i.2 <;> simp only [arms, Sum.elim_inl, Sum.elim_inr] <;> decide
    exact t b⟩
  valid _ := rfl

/-- Exact assignment costs, majority lower bound and the promise test for a fixed wiring. -/
def Gap (p q r t : ℕ) (π : Pairing k) (A : Star.XOR m n D)
    (W : Star.Port (2*(t*D)) ≃ Port k) : Prop :=
  let F := Star.balanceXOR A t
  let M := 4*t*m
  let C (w : Fin n → Label π) := cost F W w
  (∀ d, C (fun x => constant π (d x)) = base k n M + 2*(4*t*Star.errors A d)) ∧
  (∀ w, base k n M + 2*(4*t*Star.errors A (fun x => majority (w x))) ≤ C w) ∧
  ((∃ d, r*Star.errors A d ≤ m) → ∃ w, 1421*r*C w ≤ (95131*r+2842)*M) ∧
  ((∀ d, r*m ≤ 2*r*Star.errors A d + 2*m) → ∀ w, 96552*r*M ≤ 1421*r*C w + 2842*M) ∧
  (0 < M → ∀ w, (∀ u, q*C w ≤ p*C u) →
    ((∃ d, r*Star.errors A d ≤ m) → q*(1421*r*C w) ≤ p*((95131*r+2842)*M)) ∧
    ((∀ d, r*m ≤ 2*r*Star.errors A d + 2*m) → p*((95131*r+2842)*M) < q*(1421*r*C w)))

end Dense.Bill
end

namespace Dense.Block
open TSP.Mix TSP.Barrier

theorem profileIdentity {h : ℕ} {x z v : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v) (hb : z*v ≤ 1) :
    (∑ s : Bits h, value x z v s) = count h x z v (enumerate h) := by
  sorry
end Dense.Block

namespace Dense.Bill
theorem billGap (p q : ℕ) (_hp : q ≤ p) (_hq : 0 < q) (ratio : 95131*p < 96552*q) :
    ∃ r : ℕ, 0 < r ∧ p*(95131*r+2842)+2842*q < q*(96552*r) ∧
    ∀ D : ℕ, 0 < D → ∃ K : ℕ, ∀ s ≥ K, 0 < s ∧
      ∃ π : Pairing (s*D), Good π ∧ Thin π r ∧
      ∃ W : Star.Port (2*(1421*s*D)) ≃ Port (s*D),
      ∀ {m n : ℕ} (A : Star.XOR m n D), Gap p q r (1421*s) π A W := by
  sorry
end Dense.Bill
