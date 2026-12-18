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

variable {D : ℕ}

/-- A labelled occurrence bijection and one target bit per row. -/
structure XOR (m n D : ℕ) where
  occ : (Fin m × I) ≃ (Fin n × Fin D)
  rhs : Fin m → Bool

def miss (b : Bool) (u : Triple) : ℕ := if count3 u % 2 = b.toNat then 0 else 1
def errors (A : XOR m n D) (d : Fin n → Bool) :=
  ∑ i, miss (A.rhs i) (fun j => d (A.occ (i,j)).1)

abbrev Copies (m t : ℕ) := Fin m × Fin t × Bool × Bool
def locate (m t : ℕ) : Fin (4*t*m) ≃ Copies m t :=
  Fintype.equivOfCardEq (by simp [Copies]; ring)
def locateSlot (D t : ℕ) : Fin D × Fin t × Bool ≃ Fin (2*(t*D)) :=
  Fintype.equivOfCardEq (by simp;ring)

def pattern (b x y : Bool) (j : I) :=
  if j = 0 then x else if j = 1 then y else b ^^ x ^^ y
def leftOver (x y : Bool) (j : I) := if j = 0 then y else x

theorem patterns : ∀ (b x y z w : Bool) (j : I),
    pattern b x y j = pattern b z w j → leftOver x y j = leftOver z w j →
    x = z ∧ y = w := by decide +kernel

def wire (A : XOR m n D) (t : ℕ) (p : Fin (4*t*m) × I) :
    Fin n × Port (2*(t*D)) :=
  let q := locate m t p.1
  let x := A.occ (q.1,p.2)
  (x.1,pattern (A.rhs q.1) q.2.2.1 q.2.2.2 p.2,
    locateSlot D t (x.2,q.2.1,leftOver q.2.2.1 q.2.2.2 p.2))

theorem wire_injective (A : XOR m n D) (t : ℕ) : Function.Injective (wire A t) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ h
  simp only [wire,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  obtain ⟨e1,hp,e2,et,ho⟩ := h
  obtain ⟨ef,rfl⟩ := Prod.mk.inj (A.occ.injective (Prod.ext e1 e2))
  rw [ef] at hp
  obtain ⟨a,b⟩ := patterns _ _ _ _ _ _ hp ho
  exact Prod.ext ((locate m t).injective (Prod.ext ef (Prod.ext et (Prod.ext a b)))) rfl

def balanceXOR (A : XOR m n D) (t : ℕ) : Formula (4*t*m) n (2*(t*D)) :=
  Equiv.ofBijective (wire A t) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨wire_injective A t,by
    have h := Fintype.card_congr A.occ
    simp only [I,Port,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at *
    nlinarith [congrArg (fun z => 4*t*z) h]⟩)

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
end Star
