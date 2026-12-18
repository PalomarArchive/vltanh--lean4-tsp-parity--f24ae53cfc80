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

namespace Star
variable {k m n r : ℕ}

/-- For every reciprocal packing tolerance the inequality holds for
    all labelings on one connected graph at every sufficiently large size. -/
theorem arbitrarilyLarge (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∃ π : Pairing k,
    Good π ∧ Connected π ∧ Sparse π B := by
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
end Star
