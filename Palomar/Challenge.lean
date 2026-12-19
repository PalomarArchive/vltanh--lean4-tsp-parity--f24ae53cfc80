module
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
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
# A parity framework for approximation hardness in TSP
The proofs of the tour and prescribed path gaps below 81/80, 69/68 and 96552/95131 use stars, three-port trees and mixed trees respectively.
Unit graphs and two distances use explicit gadgets. Source hardness is external.
-/
@[expose] public section
set_option synthInstance.maxSize 2048
noncomputable section
open Finset
/-! ## Star pairings and signed networks -/
namespace Star
abbrev I := Fin 3
abbrev Triple := I → Bool
abbrev Bits := I → Triple
abbrev Bank (k : ℕ) := Fin k → Bits
abbrev Stub (k : ℕ) := Fin k × I × I
abbrev Pairing (k : ℕ) := Equiv.Perm (Stub k)
def readBit {k : ℕ} (s : Bank k) (e : Stub k) := s e.1 e.2.1 e.2.2
def agrees {k : ℕ} (π : Pairing k) (s t : Bank k) := ∀ e, readBit s e = readBit t (π e)
section
variable {k n : ℕ}
structure Side (k : ℕ) where (port : Fin k → Bool) (spoke : Fin k → Triple) (stub : Bank k)
def mixed (b : Bool) (t : Triple) : ℕ := if ∀ i, t i = b then 0 else 1
def cost (p : Bool) (a : Triple) (s : Bits) : ℕ := mixed p a + ∑ i, mixed (a i) (s i)
def M (a : Side k) := ∑ i, cost (a.port i) (a.spoke i) (a.stub i)
def D (a : Side k) := ∑ i, (a.port i).toNat
def Good (π : Pairing k) := ∀ a b : Side k, agrees π a.stub b.stub → min (D a + D b) (2*k - (D a + D b)) ≤ M a + M b
def uniform (a : Side k) (v : Bool) := ∀ i, a.port i = v ∧ (∀ j, a.spoke i j = v) ∧ ∀ j l, a.stub i j l = v
def Connected (π : Pairing k) := ∀ a b : Side k, agrees π a.stub b.stub → M a + M b = 0 → ∃ v, uniform a v ∧ uniform b v
abbrev Visit (k : ℕ) := Fin k × (I × I) × (I × I)
abbrev Route (k n : ℕ) := Fin n → Visit k × Visit k
def advance (i : Fin n) : Fin n := ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
def left (r : Route k n) (j : Fin n × Bool) : Stub k :=
  let v := (r j.1).1
  (v.1, if j.2 then v.2.2 else v.2.1)
def right (r : Route k n) (j : Fin n × Bool) : Stub k := if j.2 then ((r j.1).2.1, (r j.1).2.2.1) else ((r (advance j.1)).2.1, (r (advance j.1)).2.2.2)
def Live (π : Pairing k) (r : Route k n) : Prop := Function.Injective (left r) ∧ ∀ j, π (left r j) = right r j
abbrev Trail (k : ℕ) := Σ n : ℕ, Route k n
def edges (p : Trail k) : Finset (Stub k) := univ.image (left p.2)
def Sparse (π : Pairing k) (B : ℕ) := ∀ P : Finset (Trail k), (∀ p ∈ P, 0 < p.1 ∧ Live π p.2) →
    (P : Set (Trail k)).PairwiseDisjoint edges → B * P.card ≤ k
variable {m L r : ℕ}
def count3 (t : Triple) : ℕ := (t 0).toNat + (t 1).toNat + (t 2).toNat
def ones (s : Bits) := ∑ i, count3 (s i)
def weight {k : ℕ} (s : Bank k) := ∑ i, ones (s i)
def support (s : Bank k) : Finset (Stub k) := univ.filter (fun e => readBit s e)
def Balanced (a : Side k) := (∀ i, (a.port i).toNat + count3 (a.spoke i) = 2) ∧ (∀ i j, (a.spoke i j).toNat + count3 (a.stub i j) = 2) ∧ 2 * D a = k
abbrev Port (k : ℕ) := Bool × Fin k
abbrev Formula (m n k : ℕ) := (Fin m × I) ≃ (Fin n × Port k)
abbrev Label (k : ℕ) := Bool → Side k
def atPort (a : Label k) (q : Port k) : Bool := (a q.1).port q.2
def Coherent (π : Pairing k) (a : Label k) := agrees π (a true).stub (a false).stub
structure Template (k : ℕ) where
  (π : Pairing k) (signs : Label k) (slots : Equiv.Perm (Port k))
  (common : Coherent π signs) (balanced : ∀ b, Balanced (signs b)) (polarity : ∀ q, atPort signs (slots q) = q.1)
def lit (F : Formula m n k) (v : Fin n → Bool) (p : Fin m × I) : Bool := decide (v (F p).1 = (F p).2.1)
def bad (t : Triple) : ℕ := if count3 t % 2 = 0 then 1 else 0
def score (z : Fin m × I → Bool) := ∑ i, bad (fun j => z (i,j))
def violations (F : Formula m n k) (v : Fin n → Bool) := score (lit F v)
def singles (T : Template k) (F : Formula m n k) (a : Fin n → Label k)
    (p : Fin m × I) : Bool := decide (atPort (a (F p).1) (T.slots (F p).2) = (F p).2.1)
def Dense (s : Bank k) : Prop := ∀ i, ones (s i) ≠ 1
def Island (π : Pairing k) (a : Bank k × Bank k) : Prop := agrees π a.1 a.2 ∧ 0 < weight a.1 ∧ Dense a.1 ∧ Dense a.2
def Thin (π : Pairing k) (B : ℕ) : Prop := ∀ P : Finset (Bank k × Bank k), (∀ a ∈ P, Island π a) →
    (P : Set (Bank k × Bank k)).PairwiseDisjoint (fun a => support a.1) → B * P.card ≤ k
/-- The optional leaf index distinguishes centers from leaves. -/
abbrev V (k : ℕ) := Bool × Fin k × Option I
def c (b : Bool) (i : Fin k) : V k := (b,i,none)
def leaf (b : Bool) (e : Stub k) : V k := (b,e.1,some e.2.1)
def first (a : Label k) (v : V k) := match v.2.2 with
  | none => (a v.1).port v.2.1 | some j => (a v.1).spoke v.2.1 j
def rest (a : Label k) (v : V k) := match v.2.2 with
  | none => (a v.1).spoke v.2.1 | some j => (a v.1).stub v.2.1 j
def mark (x y : Bool) := decide (x = y)
def rail (T : Template k) (a : Label k) (b : Bool) (e : Stub k) := mark (readBit (T.signs b).stub e) (readBit (a b).stub e)
def uses (s : Bool) (t : Triple) (p : Bool) (u : Triple) (b : Bool) : ℕ := ((s == b) && (p == b)).toNat + count3 (fun j => (t j == b) && (u j == b))
def loadAt (T : Template k) (a : Label k) (v : V k) (b : Bool) := uses (first T.signs v) (rest T.signs v) (first a v) (rest a v) b
abbrev Link (k : ℕ) := Port k ⊕ (Bool × Fin k × I) ⊕ Stub k
def src : Link k → V k | .inl (b,i) => c b i | .inr (.inl (b,i,_)) => c b i | .inr (.inr e) => leaf true e
def dst (T : Template k) : Link k → Option (V k)
  | .inl _ => none | .inr (.inl (b,i,j)) => some (b,i,some j) | .inr (.inr e) => some (leaf false (T.π e))
def chosen (T : Template k) (a : Label k) : Link k → Prop
  | .inl (b,i) => (T.signs b).port i = (a b).port i | .inr (.inl (b,i,j)) => (T.signs b).spoke i j = (a b).spoke i j
  | .inr (.inr e) => rail T a true e = true
end
section
variable {L k m n : ℕ}
/-- The parity is constant along a chain. Two missing links would isolate an interior city. -/
structure Chain (L : ℕ) where (mult : Fin L → ℕ) (bit : ℕ) (small : bit ≤ 1) (same : ∀ i, mult i % 2 = bit) (gap : ∀ i j, mult i = 0 → mult j = 0 → i = j)
def Whole (p : Chain L) := ∀ i, 0 < p.mult i
def lengthPaid (p : Chain L) := ∑ i, p.mult i
structure Flow (n m k L : ℕ) where
  (bits : Fin n → Label k) (extra : Fin n → Link k → ℕ)
  (check : Fin n → V k → Bool → Chain L) (arm : Fin m × I → Chain L) (stem : Fin m → Chain L)
def EvenFlow (T : Template k) (F : Formula m n k) (w : Flow n m k L) :=
  (∀ x, Coherent T.π (w.bits x)) ∧ (∀ x v b, ((w.check x v true).bit + (w.check x v false).bit +
     loadAt T (w.bits x) v b) % 2 = 0) ∧ (∀ p, (w.arm p).bit = (singles T F w.bits p).toNat) ∧ (∀ i, (w.stem i).bit = (∑ j, (w.arm (i,j)).bit) % 2)
structure Cut (n m k : ℕ) where (node : Fin n → V k → Bool → Bool) (literal : Fin m × I → Bool) (center : Fin m → Bool)
def polarityAt (T : Template k) : Link k → Bool
  | .inl (b,i) => (T.signs b).port i | .inr (.inl (b,i,j)) => (T.signs b).spoke i j | .inr (.inr e) => readBit (T.signs true).stub e
def across (T : Template k) (F : Formula m n k) (z : Cut n m k) (x : Fin n) : Link k → Bool
  | .inl q => z.literal (F.symm (x,T.slots.symm q)) | .inr (.inl (b,i,j)) => z.node x (b,i,some j) ((T.signs b).spoke i j)
  | .inr (.inr e) => z.node x (leaf false (T.π e)) (readBit (T.signs true).stub e)
/-- The common hub has color false. A broken chain imposes no equality on its ends. -/
def NoCrossing (T : Template k) (F : Formula m n k) (w : Flow n m k L) (z : Cut n m k) :=
  (∀ x v b, Whole (w.check x v b) → z.node x v true = z.node x v false) ∧
  (∀ p, Whole (w.arm p) → z.literal p = z.center p.1) ∧ (∀ i, Whole (w.stem i) → z.center i = false) ∧ (∀ x e, chosen T (w.bits x) e ∨ 0 < w.extra x e →
    z.node x (src e) (polarityAt T e) = across T F z x e)
def Spanning (T : Template k) (F : Formula m n k) (w : Flow n m k L) := ∀ z : Cut n m k, NoCrossing T F w z →
    (∀ x v b, z.node x v b = false) ∧ (∀ p, z.literal p = false) ∧ ∀ i, z.center i = false
def checkerCost (T : Template k) (w : Flow n m k L) (x : Fin n) (v : V k) := 2*(lengthPaid (w.check x v true) + lengthPaid (w.check x v false)) +
    L*(loadAt T (w.bits x) v true + loadAt T (w.bits x) v false)
def rowCost (T : Template k) (F : Formula m n k) (w : Flow n m k L) (i : Fin m) := (∑ j, lengthPaid (w.arm (i,j))) + 2*lengthPaid (w.stem i) +
    L * count3 (fun j => singles T F w.bits (i,j))
def networkCost (T : Template k) (F : Formula m n k) (w : Flow n m k L) :=
  (∑ x, ((∑ v, checkerCost T w x v) + 4*L * ∑ e, w.extra x e)) + ∑ i, rowCost T F w i
end
section
variable {k m n r : ℕ}
def Yes (r : ℕ) (F : Formula m n k) := ∃ d, r * violations F d ≤ m
def No (r : ℕ) (F : Formula m n k) := ∀ d, r*m ≤ 2*r*violations F d + 2*m
def Gap (T : Template k) (r : ℕ) := ∀ {m n : ℕ} (F : Formula m n k),
    (Yes r F → ∃ w : Flow n m k r, EvenFlow T F w ∧ Spanning T F w ∧ networkCost T F w ≤ (80*r+8)*m) ∧
    (No r F → ∀ w : Flow n m k r, EvenFlow T F w → Spanning T F w → 81*r*m ≤ networkCost T F w + 108*m)
end
section
variable {m n D t : ℕ}
/-- The occurrence map labels every slot of every row by its variable and index. -/
structure XOR (m n D : ℕ) where (occ : (Fin m × I) ≃ (Fin n × Fin D)) (rhs : Fin m → Bool)
def miss (b : Bool) (u : Triple) : ℕ := if count3 u % 2 = b.toNat then 0 else 1
def errors (A : XOR m n D) (d : Fin n → Bool) := ∑ i, miss (A.rhs i) (fun j => d (A.occ (i,j)).1)
abbrev Copies (m t : ℕ) := Fin m × Fin t × Bool × Bool
def locate (m t : ℕ) : Fin (4*t*m) ≃ Copies m t :=
  let tag : Fin 4 ≃ Bool × Bool := (finProdFinEquiv (m:=2) (n:=2)).symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)
  (finCongr (show 4*t*m = m*(t*4) by ring)).trans (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv.symm.trans
      (Equiv.prodCongr (Equiv.refl _) tag))))
def locateSlot (D t : ℕ) : Fin D × Fin t × Bool ≃ Fin (2*(t*D)) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans
    finProdFinEquiv)).trans (finProdFinEquiv.trans (finCongr (show D*(t*2) = 2*(t*D) by ring)))
def pattern (b x y : Bool) (j : I) := if j = 0 then x else if j = 1 then y else b ^^ x ^^ y
def leftOver (x y : Bool) (j : I) := if j = 0 then y else x
theorem patterns : ∀ (b x y z w : Bool) (j : I), pattern b x y j = pattern b z w j → leftOver x y j = leftOver z w j →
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
  let q := locate m t p.1; let x := A.occ (q.1,p.2)
  (x.1,pattern (A.rhs q.1) q.2.2.1 q.2.2.2 p.2, locateSlot D t (x.2,q.2.1,leftOver q.2.2.1 q.2.2.2 p.2))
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
/-! ## Integer distances, tours and paths -/
namespace Journey
section
variable {X E : Type}
structure Net (X E : Type) where (a b : E → X) (w : E → ℕ) (pos : ∀ e, 0 < w e)
def Metric (d : X → X → ℕ) : Prop := (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z)
def Tour (root : X) (l : List X) := l.Nodup ∧ root ∉ l ∧ ∀ x, x = root ∨ x ∈ l
def fare (d : X → X → ℕ) (x : X) : List X → X → ℕ | [], y => d x y | v :: l, y => d x v + fare d v l y
variable [DecidableEq X] [Fintype E]
def offer (G : Net X E) (D : X → X → ℕ) (x y : X) : Option (E × Bool) → ℕ
  | none => D x y | some (e,true) => if x = G.a e then G.w e + D (G.b e) y else D x y | some (e,false) => if x = G.b e then G.w e + D (G.a e) y else D x y
def distTable (G : Net X E) (cap : ℕ) : ℕ → X → X → ℕ
  | 0, x, y => if x = y then 0 else cap | t+1, x, y => univ.inf' ⟨none,mem_univ _⟩ (offer G (distTable G cap t) x y)
def matrix (G : Net X E) (cap : ℕ) := distTable G cap cap
end
variable {X R B : Type} {l : ℕ}
structure Mesh (X R B : Type) where (rail : Net X R) (path : Net X B)
abbrev Site (X B : Type) (l : ℕ) := X ⊕ (B × Fin l)
abbrev Segment (R B : Type) (l : ℕ) := R ⊕ (B × Fin (l+1))
def before (u : X) (b : B) (i : Fin (l+1)) : Site X B l := Fin.cases (motive:=fun _ => Site X B l) (.inl u) (fun j => .inr (b,j)) i
def after (v : X) (b : B) (i : Fin (l+1)) : Site X B l := Fin.lastCases (motive:=fun _ => Site X B l) (.inl v) (fun j => .inr (b,j)) i
def subdivide (M : Mesh X R B) (l : ℕ) : Net (Site X B l) (Segment R B l) where
  a := Sum.elim (fun e => .inl (M.rail.a e)) (fun p => before (M.path.a p.1) p.1 p.2)
  b := Sum.elim (fun e => .inl (M.rail.b e)) (fun p => after (M.path.b p.1) p.1 p.2)
  w := Sum.elim M.rail.w (fun p => M.path.w p.1)
  pos := by rintro (e|⟨b,i⟩); exact M.rail.pos e; exact M.path.pos b
end Journey
namespace Star
open Journey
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
  | .inl q => literal (F.symm (x,T.slots.symm q)) | .inr (.inl (b,i,j)) => node x (b,i,some j) ((T.signs b).spoke i j)
  | .inr (.inr e) => node x (leaf false (T.π e)) (readBit (T.signs true).stub e)
def pathStart : Bundle n m k → Joint n m k
  | .inl (x,v,_) => node x v true | .inr (.inl p) => literal p | .inr (.inr i) => center i
def pathEnd : Bundle n m k → Joint n m k
  | .inl (x,v,_) => node x v false | .inr (.inl p) => center p.1 | .inr (.inr _) => none
def pathWeight : Bundle n m k → ℕ | .inl _ => 2 | .inr (.inl _) => 1 | .inr (.inr _) => 2
theorem positive_weight (p : Bundle n m k) : 0 < pathWeight p := by
  rcases p with p|q|i <;> exact Nat.zero_lt_succ _
def frame (T : Template k) (F : Formula m n k) (l : ℕ) : Mesh (Joint n m k) (Rails n k) (Bundle n m k) where
  rail := ⟨fun e => node e.1 (src e.2) (polarityAt T e.2),
    fun e => far T F e.1 e.2,fun _ => 2*(l+1), fun _ => Nat.mul_pos (Nat.zero_lt_succ 1) (Nat.zero_lt_succ l)⟩
  path := ⟨pathStart,pathEnd,pathWeight,positive_weight⟩
def graph (T : Template k) (F : Formula m n k) (l : ℕ) :
    Net (City n m k l) (Road n m k l) := subdivide (frame T F l) l
def rounds (m r : ℕ) := (82*r+6)*m
def output (T : Template k) (F : Formula m n k) (l : ℕ) := matrix (graph T F l) (rounds m (l+1))
def offers (n m k l : ℕ) := rounds m (l+1) * (Fintype.card (City n m k l))^2 * (1+2*Fintype.card (Road n m k l))
/-- Costs and dimensions refer to the integer metric computed by the distance table. -/
def MetricGap (l t : ℕ) (T : Template (2*(t*D))) := ∀ {m n : ℕ} (A : XOR m n D),
  let r := l+1; let M := 4*t*m; let k := 2*(t*D); let d := output T (balanceXOR A t) l; let root := hubCity n M k l
  Metric d ∧ Fintype.card (City n M k l) = 1 + 28*r*M ∧ 2*Fintype.card (Road n M k l) = (51+56*r)*M ∧
  offers n M k l ≤ (82*r+6)*(1+28*r)^2*(52+56*r)*(M+1)^4 ∧ ((∃ x, r * errors A x ≤ m) → ∃ order, Tour root order ∧ fare d root order root ≤ (80*r+8)*M) ∧
  ((∀ x, r*m ≤ 2*r*errors A x + 2*m) → ∀ order, Tour root order → 81*r*M ≤ fare d root order root + 108*M)
def Decides (p q l t : ℕ) (T : Template (2*(t*D))) := ∀ {m n : ℕ}, 0 < m → ∀ A : XOR m n D,
  let r := l+1; let M := 4*t*m; let k := 2*(t*D); let d := output T (balanceXOR A t) l; let root := hubCity n M k l
  ∀ order, Tour root order → (∀ u, Tour root u → q * fare d root order root ≤ p * fare d root u root) →
    ((∃ x, r*errors A x ≤ m) → q * fare d root order root ≤ p * ((80*r+8)*M)) ∧
    ((∀ x, r*m ≤ 2*r*errors A x + 2*m) → p * ((80*r+8)*M) < q * fare d root order root)
def Reduction (p q : ℕ) := ∃ l : ℕ, 3 ≤ l+1 ∧ p*(80*(l+1)+8) + 108*q < q*(81*(l+1)) ∧ ∀ D : ℕ, 0 < D → ∃ K : ℕ, ∀ t ≥ K, 0 < t ∧
      ∃ T : Template (2*(t*D)), MetricGap (D:=D) l t T ∧ Decides (D:=D) p q l t T
end
end Star
namespace Journey
variable {X : Type}
def terminal (d : X → X → ℕ) (root : X) : Option X → Option X → ℕ
  | none, none => 0 | none, some y => max 1 (d root y) | some x, none => max 1 (d x root) | some x, some y => d x y
def Path (s t : X) (order : List X) : Prop := s ≠ t ∧ order.Nodup ∧ s ∉ order ∧ t ∉ order ∧ ∀ x, x = s ∨ x = t ∨ x ∈ order
def PathGap (p q r M : ℕ) (yes no : Prop) (d : X → X → ℕ) (s t : X) : Prop := Metric d ∧ (yes → ∃ o, Path s t o ∧ fare d s o t ≤ (80*r+8)*M) ∧
  (no → ∀ o, Path s t o → 81*r*M ≤ fare d s o t + 108*M) ∧ ∀ o, Path s t o → (∀ u, Path s t u → q * fare d s o t ≤ p * fare d s u t) →
    (yes → q * fare d s o t ≤ p * ((80*r+8)*M)) ∧ (no → p * ((80*r+8)*M) < q * fare d s o t)
end Journey
namespace Star
open Journey
def PathReduction (p q : ℕ) : Prop := ∃ l : ℕ, 3 ≤ l+1 ∧ p*(80*(l+1)+8) + 108*q < q*(81*(l+1)) ∧ ∀ D : ℕ, 0 < D → ∃ K : ℕ, ∀ t ≥ K, 0 < t ∧
      ∃ T : Template (2*(t*D)), MetricGap (D:=D) l t T ∧ Decides (D:=D) p q l t T ∧ ∀ {m n : ℕ}, 0 < m → ∀ A : XOR m n D,
        let r := l+1; let M := 4*t*m; let k := 2*(t*D); let d := output T (balanceXOR A t) l; let root := hubCity n M k l
        Fintype.card (Option (City n M k l)) = 2 + 28*r*M ∧ PathGap p q r M (∃ x, r*errors A x ≤ m) (∀ x, r*m ≤ 2*r*errors A x + 2*m)
          (terminal d root) (some root) none
end Star
namespace Star
variable {k m n r : ℕ}
theorem arbitrarilyLarge (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∃ π : Pairing k,
    Good π ∧ Connected π ∧ Sparse π B ∧ Thin π B := by sorry
theorem unboundedGap (p q : ℕ) (_hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    ∃ r : ℕ, 3 ≤ r ∧ p*(80*r+8) + 108*q < q*(81*r) ∧ ∃ K : ℕ, ∀ l ≥ K, ∃ T : Template (2*l),
        Good T.π ∧ Connected T.π ∧ Sparse T.π r ∧ Thin T.π r ∧ Gap T r := by sorry
theorem xorGap (p q : ℕ) (hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) : ∃ r : ℕ, 3 ≤ r ∧ p*(80*r+8) + 108*q < q*(81*r) ∧
    ∀ D : ℕ, 0 < D → ∃ t : ℕ, 0 < t ∧ ∃ T : Template (2*(t*D)), ∀ {m n : ℕ} (A : XOR m n D), (∀ d, violations (balanceXOR A t) d = 4*t*errors A d) ∧
      ((∃ d, r*errors A d ≤ m) → ∃ w : Flow n (4*t*m) (2*(t*D)) r, EvenFlow T (balanceXOR A t) w ∧ Spanning T (balanceXOR A t) w ∧
        networkCost T (balanceXOR A t) w ≤ (80*r+8)*(4*t*m)) ∧ ((∀ d, r*m ≤ 2*r*errors A d + 2*m) → ∀ w : Flow n (4*t*m) (2*(t*D)) r,
        EvenFlow T (balanceXOR A t) w → Spanning T (balanceXOR A t) w → 81*r*(4*t*m) ≤ networkCost T (balanceXOR A t) w + 108*(4*t*m)) := by sorry
theorem compareCost {T : Template k} {p q : ℕ} (_hq : 0 < q)
    (sep : p*(80*r+8) + 108*q < q*(81*r)) (gap : Gap T r)
    (hm : 0 < m) (F : Formula m n k) (w : Flow n m k r)
    (he : EvenFlow T F w) (hs : Spanning T F w)
    (approx : ∀ u : Flow n m k r, EvenFlow T F u → Spanning T F u → q * networkCost T F w ≤ p * networkCost T F u) :
    (Yes r F → q * networkCost T F w ≤ p * ((80*r+8)*m)) ∧ (No r F → p * ((80*r+8)*m) < q * networkCost T F w) := by sorry
theorem metricTSP (p q : ℕ) (hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    Reduction p q := by sorry
theorem ratio99 : Reduction 99 98 := by sorry
theorem pathTSP (p q : ℕ) (hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    PathReduction p q := by sorry
end Star
section
attribute [local instance high] Zero.ofOfNat0 instPowNat
/-! ## Homogeneous interval certificates -/
namespace TSP.Hom
/-- Coefficients are in ascending powers of the numerator coordinate. -/
abbrev Poly := List Nat
def ev (x y : Nat) : Poly → Nat | [] => 0 | a :: t => a * x ^ t.length + y * ev x y t
def plus : Poly → Poly → Poly | a :: p, b :: q => (a+b) :: plus p q | _, _ => []
def scale (a : Nat) : Poly → Poly | [] => [] | b :: t => (a*b) :: scale a t
def line (a b : Nat) (p : Poly) : Poly := plus (scale a (p ++ [0])) (0 :: scale b p)
def lp (a b : Nat) : Nat → Poly | 0 => [1] | n+1 => line a b (lp a b n)
def change (c d a b : Nat) : Poly → Poly
  | [] => [] | i :: t => plus (scale i (lp c d t.length)) (line a b (change c d a b t))
def times (b : Nat) (q : Poly) : Poly → Poly
  | [] => List.replicate q.length 0 | a :: t => plus (scale a ((b :: q) ++ List.replicate t.length 0)) (0 :: times b q t)
end TSP.Hom
namespace TSP.Block
open TSP.Hom
def mul (p q : Poly) : Poly := List.casesOn q [] (fun a t => times a t p)
def mono (n k c : Nat) : Poly := List.replicate k 0 ++ c :: List.replicate (n-k) 0
structure Branch where (zero one : Poly)
def stub : Branch := ⟨[1,0],[0,1]⟩
def join (z u v w : Branch) : Branch :=
  let t i j l := mul (mul i j) l
  let two := plus (t u.one v.one w.zero)
    (plus (t u.one v.zero w.one) (t u.zero v.one w.one))
  let one := plus (t u.one v.zero w.zero)
    (plus (t u.zero v.one w.zero) (t u.zero v.zero w.one))
  ⟨plus (mul z.zero (t u.zero v.zero w.zero)) (mul z.one two), plus (mul z.zero (t u.one v.one w.one)) (mul z.one one)⟩
def tree (port z : Branch) : Poly :=
  let leaf := join z stub stub stub; let outer := join z leaf leaf port; let bridge := join z outer stub stub; let middle := join z bridge leaf port
  plus (mul bridge.zero middle.zero) (mul bridge.one middle.one)
def lowTree := tree ⟨[0,0,1],[10,0,0]⟩ ⟨[10,0,0],[0,0,1]⟩
def highTree := tree ⟨[0,0,0,0,1],[1,0,0,0,0]⟩ ⟨[17],[1]⟩
structure Triples where (i j k : Nat)
def splitCost (i : Nat) := if i = 1 ∨ i = 2 then 1 else 0
def Triples.splits (r : Triples) := splitCost r.i + splitCost r.j + splitCost r.k
def Triples.has (r : Triples) (i : Nat) : Bool := r.i == i || r.j == i || r.k == i
def Triples.a (r : Triples) := (!r.has 0).toNat
def Triples.c (r : Triples) := (r.has 0 && r.has 3).toNat
def Triples.stubs (r : Triples) := r.i + r.j + r.k
def triples : List Triples := (List.range 4).flatMap fun i => (List.range 4).flatMap fun j => (List.range 4).map fun k => ⟨i,j,k⟩
def starTerm (low : Bool) (r : Triples) : Poly :=
  let s := r.splits
  if low then mono 14 (r.stubs + 4*s - 4*r.a) (3^s * 4^(2+r.a-s)) else mono 9 (r.stubs + 3 - 6*(r.a+r.c)) (3^s * 32^(3-s-r.c))
def star (low : Bool) : Poly := triples.foldr (fun r sum => plus (starTerm low r) sum) (List.replicate (if low then 15 else 10) 0)
def binomial (n : Nat) : Poly := Nat.rec (motive := fun _ => Poly) [1] (fun _ q => mul q [1,0,1]) n
end TSP.Block
namespace TSP.Rates
open TSP.Hom TSP.Block
def low := (lowTree.drop 6).take 29
def high := (highTree.drop 1).take 30
def decay (p r : Poly) (x y : Nat) : Prop := 32 * (ev x y p ^ 2 * x^2) + y^2 * ev x y r < 32 * (ev x y r * x^2) ∧
  ∀ n : Nat, (32 * (ev x y p ^ 2 * x^2))^n ≤ ((32*x^2-y^2)*ev x y r)^n
theorem uniformDecay (u v : Nat) (hv : 0 < v) : decay low (scale (10^20) (binomial 19) ++ List.replicate 18 0) (2*u+2*v) v ∧
    decay high (List.replicate 10 0 ++ scale (17^17) (binomial 19) ++ List.replicate 10 0) (2*u+2*v) (u+2*v) ∧
    decay (star true) (scale 256 (binomial 9) ++ List.replicate 10 0) (5*u+5*v) (3*v) ∧
    decay (star false) (scale (32^5) (binomial 9)) (5*u+5*v) (3*u+5*v) := by sorry
end TSP.Rates
namespace TSP.Mix
open TSP.Hom TSP.Block
/-- Odd leaves, multiplicity and the undominated pairs of mixed count and selected ports. -/
abbrev Profile := Nat × Nat × List (Nat × Nat)
def words (alphabet : List Nat) (n : Nat) : List (List Nat) :=
  Nat.rec (motive := fun _ => List (List Nat)) [[]] (fun _ rest => alphabet.flatMap fun i => rest.map (i :: ·)) n
abbrev MD := Nat × Nat
def dominates (a b : MD) : Bool := a.1 ≤ b.1 && b.2 + a.1 ≤ a.2 + b.1
def push (xs : List MD) (a : MD) : List MD := if xs.any (fun b => dominates b a) then xs else
    let ys := xs.filter (fun b => !dominates a b)
    (ys.filter (fun b => b.1 < a.1)) ++ [a] ++ (ys.filter (fun b => a.1 < b.1))
def assignment (h : Nat) (cs es : List Nat) : MD :=
  let mixed (k : Nat) := if k = 1 ∨ k = 2 then 1 else 0
  let hubs := if h = 4 then (if es.sum = 2 then 1 else 0)
              else mixed (es.take 3).sum + mixed (es.drop 3).sum
  let totals := List.zipWith Nat.add cs es
  (hubs + (totals.map mixed).sum, (totals.map (fun n => n%2)).sum)
def oneProfile (h : Nat) (cs : List Nat) : Profile :=
  let masks := (words [0,1] h).filter (fun es => es.sum % 2 == 0); let front := masks.foldl (fun fs es => push fs (assignment h cs es)) []
  (cs.sum, 2^(cs.filter (· == 1)).length, front)
def collect (ps : List Profile) (a : Profile) : List Profile :=
  let same (b : Profile) := a.1 == b.1 && a.2.2 == b.2.2
  if ps.any same then ps.map (fun b => if same b then (b.1, b.2.1+a.2.1, b.2.2) else b) else ps ++ [a]
def enumerate (h : Nat) : List Profile := (words [0,1,2] h).foldl (fun ps cs => collect ps (oneProfile h cs)) []
structure Row where (lo hi den c i a k num : Nat)
def first : Row := ⟨0,9,20,1,0,5,2,1⟩
def middle : Row := ⟨9,12,20,6,2,2,3,1⟩
def last : Row := ⟨3,5,5,15,4,1,4,1⟩
def penultimate : Row := ⟨12,19,20,151,4,1,4,10⟩
def endpoint : Row := ⟨19,20,20,151,4,1,4,10⟩
def tr (r : Row) (p : Poly) := change r.den r.den r.lo r.hi p
def powP (p : Poly) (n : Nat) := Nat.rec (motive := fun _ => Poly) [1] (fun _ q => mul p q) n
def nodes (h : Nat) := h + (if h = 4 then 1 else 2)
def shift (h : Nat) (r : Row) := if r.lo = 0 then 0 else r.k*h
def remove (r : Row) := if r.lo = 0 then 3 else 0
def upper (h : Nat) (r : Row) (f : Profile) : Poly :=
  let u := f.1; let cut := remove r; let n0 := r.k-r.i+2; let n1 := 3-cut; let n := 10*h - n0*(2*h-u) - n1*u; let z := r.c*r.a
  let even := tr r (plus (mono n0 0 z) (mono n0 n0 (3*r.num))); let odd := tr r (plus (mono n1 n1 z) (mono n1 (r.k-r.i+1-cut) (3*r.num)))
  let option (md : Nat × Nat) :=
    let m := md.1; let d := md.2; let e := shift h r + cut*u + r.k*m - r.i*m - r.k*d; let c := r.num^m*r.c^(nodes h-m)*r.a^(nodes h+d-m)
    tr r (mono n e c)
  let best := f.2.2.foldr (fun md prev => List.zipWith Nat.max (option md) prev)
    (List.replicate (n+1) 0)
  scale f.2.1 (mul (mul (powP even (2*h-u)) (powP odd u)) best)
def actualTop (h : Nat) (r : Row) : Poly := (enumerate h).foldr (fun f p => plus (upper h r f) p) (List.replicate (10*h+1) 0)
def base (h : Nat) (r : Row) : Poly :=
  let e := shift h r - r.i*(h/2); let c := r.num^(h/2)*((r.c*r.a)^(2*h+nodes h)/r.c^(h/2))
  tr r (mul (mono (4*h) e c) (binomial (3*h)))
def actualRate (r : Row) (x y : Nat) : Prop := ∀ n : Nat, 0 < n → (ev x y (actualTop 4 r) ^ 7 * ev x y (actualTop 6 r) ^ 2)^n <
    (ev x y (base 4 r) ^ 7 * ev x y (base 6 r) ^ 2)^n
def sharpRate (r : Row) (x y : Nat) : Prop := ∀ n : Nat, 0 < n → (ev x y (actualTop 4 r) ^ 46 * ev x y (actualTop 6 r) ^ 13)^n <
    (ev x y (base 4 r) ^ 46 * ev x y (base 6 r) ^ 13)^n
/- The real evaluator has a separate auxiliary matcher from Hom.ev. -/
set_option bootstrap.genMatcherCode false in
def value (u v : ℝ) : Poly → ℝ | [] => 0 | a :: t => a * u ^ t.length + v * value u v t
def realMargin (p r : Poly) (x y : ℝ) : Prop := 32 * (value x y p ^ 2 * x^2) + y^2 * value x y r < 32 * (value x y r * x^2) ∧
  ∀ j : ℕ, (32 * (value x y p ^ 2 * x^2))^j ≤ ((32*x^2-y^2)*value x y r)^j
end TSP.Mix
namespace TSP.Rates
open TSP.Mix TSP.Hom TSP.Block
theorem realUniformDecay (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) : realMargin low (scale (10^20) (binomial 19) ++ List.replicate 18 0) (2*u+2*v) v ∧
    realMargin high (List.replicate 10 0 ++ scale (17^17) (binomial 19) ++ List.replicate 10 0) (2*u+2*v) (u+2*v) ∧
    realMargin (star true) (scale 256 (binomial 9) ++ List.replicate 10 0) (5*u+5*v) (3*v) ∧
    realMargin (star false) (scale (32^5) (binomial 9)) (5*u+5*v) (3*u+5*v) := by sorry
theorem mixture (x y : Nat) (hy : 0 < y) :
    actualRate first x y ∧ actualRate middle x y ∧ actualRate last x y := by sorry
theorem weightedMixture (x y : Nat) (hy : 0 < y) : sharpRate first x y ∧ sharpRate middle x y ∧
    sharpRate penultimate x y ∧ sharpRate endpoint x y := by sorry
end TSP.Rates
end
/-! ## Boundary maxima and mixed pairings -/
namespace TSP.Barrier
open TSP.Mix
def maximum (z v : ℝ) (l : List MD) := l.foldr (fun md t => max (z^md.1*v^md.2) t) 0
def count (h : ℕ) (x z v : ℝ) (l : List Profile) := l.foldr (fun a t => a.2.1 * (1+3*x^2*z)^(2*h-a.1) * (x^3+3*x*z)^a.1 * maximum z v a.2.2 + t) 0
def R (x : ℝ) (h : ℕ) (z v : ℝ) := count h x z v (enumerate h) / ((1+x^2)^(3*h)*(z*v)^(h/2))
def limit (a c : ℕ) : ℝ := 1 + 1 / (2*(4+9*(13*(a:ℝ)+20*c)/(4*a+6*c)))
end TSP.Barrier
open TSP.Mix TSP.Barrier
namespace Dense.Block
abbrev Leaf := Fin 3 → Bool
abbrev Arm := Bool → Leaf
abbrev Bits (h : ℕ) := Fin h → Arm
variable {h : ℕ}
def ones (s : Bits h) := ∑ i, ∑ b, ∑ j, (s i b j).toNat
def masks (h : ℕ) := (words [0,1] h).filter (fun es => es.sum % 2 == 0)
def weight (t : Leaf) := ∑ j, (t j).toNat
def split (t : Leaf) : ℕ := if weight t = 0 ∨ weight t = 3 then 0 else 1
def pair (a : Arm) := ∑ b, weight (a b) % 2
def counts (s : Bits h) := List.ofFn (fun i => pair (s i))
def splits (s : Bits h) := ∑ i, ∑ b, split (s i b)
def mixed (s : Bits h) (es : List ℕ) := splits s + (assignment h (counts s) es).1
def ports (s : Bits h) (es : List ℕ) := (assignment h (counts s) es).2
def value (x z v : ℝ) (s : Bits h) := x^ones s * z^splits s * maximum z v ((masks h).map (assignment h (counts s)))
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
def Island (π : Pairing k) (a : Bank k × Bank k) : Prop := agrees π a.1 a.2 ∧ 0 < weight a.1 ∧ (∀ i, degree a.1 i ≠ 1) ∧ ∀ i, degree a.2 i ≠ 1
def Thin (π : Pairing k) (B : ℕ) : Prop := ∀ P : Finset (Bank k × Bank k), (∀ a ∈ P, Island π a) →
    (P : Set (Bank k × Bank k)).PairwiseDisjoint (fun a => support a.1) → B * P.card ≤ k
abbrev Column := Fin 499 ⊕ Fin 141
def arms : Column → ℕ := Sum.elim (fun _ => 4) (fun _ => 6)
abbrev Index (k : ℕ) := Fin k × Column
abbrev Pins (i : Column) := Fin (arms i) × Bool × Fin 3
def socket : (Σ i : Column, Pins i) ≃ Fin 17052 := Fintype.equivOfCardEq (by
  have pins (i : Column) : Fintype.card (Pins i) = arms i * 6 := by simp [Pins]
  rw [Fintype.card_sigma]
  simp_rw [pins]
  rw [Fintype.sum_sum_type]
  simp [arms])
def position (k : ℕ) : (Σ i : Index k, Pins i.2) ≃ Stub k where
  toFun a := (a.1.1, socket ⟨a.1.2, a.2⟩)
  invFun a := ⟨(a.1, (socket.symm a.2).1), (socket.symm a.2).2⟩
  left_inv := by
    rintro ⟨⟨g,i⟩,p⟩
    exact congrArg (fun z : Σ i : Column, Pins i => (⟨(g,z.1),z.2⟩ : Σ i : Index k, Pins i.2)) (socket.symm_apply_apply ⟨i,p⟩)
  right_inv := by rintro ⟨g,e⟩; simp
def unpack (k : ℕ) : Bank k ≃ ((i : Index k) → Block.Bits (arms i.2)) := ((Equiv.arrowCongr (position k).symm (Equiv.refl Bool)).trans
    (Equiv.piCurry fun (i : Index k) (_ : Pins i.2) => Bool)).trans (Equiv.piCongrRight fun _ =>
        (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.curry _ _ _))
abbrev Masks (k : ℕ) := (i : Index k) → {e : List ℕ // e ∈ Block.masks (arms i.2)}
def mixed (s : Bank k) (e : Masks k) := ∑ i, Block.mixed (unpack k s i) (e i).val
def ports (s : Bank k) (e : Masks k) := ∑ i, Block.ports (unpack k s i) (e i).val
def Good (π : Pairing k) : Prop := ∀ s t : Bank k, agrees π s t → ∀ e f : Masks k,
    let d := ports s e + ports t f
    min d (5684*k-d) ≤ mixed s e + mixed t f
end Dense
namespace TSP.Barrier
theorem realDecay {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : ∃ z v : ℝ, 0 < z ∧ 1 ≤ v ∧ z*v ≤ 1 ∧ z ≤ x^2 ∧
      R x 4 z v ^ 499 * R x 6 z v ^ 141 ≤ 1 - x^2/100000 := by sorry
theorem strictBounds {z v : ℝ} (hz : 0 < z) (hv : 0 < v) : 1 < R (79/80) 4 z v ∧ 1 < R (79/80) 4 z v ^ 85 * R (79/80) 6 z v ^ 24 := by sorry
theorem commonCeiling {z v : ℝ} (hz : 0 < z) (hv : 0 < v) {a c : ℕ} (h : 0 < a+c)
    (test : R (79/80) 4 z v ^ a * R (79/80) 6 z v ^ c ≤ 1) : 24*a < 85*c ∧ limit a c < 16443/16201 := by sorry
end TSP.Barrier
namespace Dense
theorem mixedGraph (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∃ π : Pairing k, Good π ∧ Thin π B := by sorry
end Dense
namespace Dense.Bill
set_option maxHeartbeats 3000000
variable {k h M m n a D : ℕ} {π : Pairing k}
abbrev Port (k : ℕ) := Bool × (Σ i : Index k, Fin (arms i.2))
structure Label (π : Pairing k) where (bank : Bool → Bank k) (mask : Bool → Masks k) (valid : agrees π (bank true) (bank false))
def totals (s : Block.Bits h) (e : List ℕ) := List.zipWith Nat.add (Block.counts s) e
def bit (s : Block.Bits h) (e : List ℕ) (j : Fin h) := decide ((totals s e).getD j.val 0 % 2 = 1)
def read (w : Label π) (u : Port k) := bit (unpack k (w.bank u.1) u.2.1) (w.mask u.1 u.2.1).val u.2.2
def charge (w : Label π) := mixed (w.bank true) (w.mask true) + mixed (w.bank false) (w.mask false)
def majority (w : Label π) := decide (2842*k < ∑ u, (read w u).toNat)
def selected (F : Star.Formula M n a) (W : Star.Port a ≃ Port k) (w : Fin n → Label π)
    (p : Fin M × Star.I) := decide (read (w (F p).1) (W (F p).2) = (F p).2.1)
def base (k n M : ℕ) := 6 * (18614*k*n) + 8*M
def cost (F : Star.Formula M n a) (W : Star.Port a ≃ Port k) (w : Fin n → Label π) := base k n M + 2 * ((∑ x, charge (w x)) + Star.score (selected F W w))
def constant (π : Pairing k) (b : Bool) : Label π where
  bank _ _ := b
  mask _ i := ⟨List.replicate (arms i.2) b.toNat, by
    have t : ∀ u : Bool, List.replicate (arms i.2) u.toNat ∈ Block.masks (arms i.2) := by
      cases i.2 <;> simp only [arms, Sum.elim_inl, Sum.elim_inr] <;> decide
    exact t b⟩
  valid _ := rfl
/-- This gap prices mixed vertices and failed rows, before connecting the pieces. -/
def Gap (p q r t : ℕ) (π : Pairing k) (A : Star.XOR m n D)
    (W : Star.Port (2*(t*D)) ≃ Port k) : Prop :=
  let F := Star.balanceXOR A t; let M := 4*t*m; let C (w : Fin n → Label π) := cost F W w
  (∀ d, C (fun x => constant π (d x)) = base k n M + 2*(4*t*Star.errors A d)) ∧
  (∀ w, base k n M + 2*(4*t*Star.errors A (fun x => majority (w x))) ≤ C w) ∧ ((∃ d, r*Star.errors A d ≤ m) → ∃ w, 1421*r*C w ≤ (95131*r+2842)*M) ∧
  ((∀ d, r*m ≤ 2*r*Star.errors A d + 2*m) → ∀ w, 96552*r*M ≤ 1421*r*C w + 2842*M) ∧ (0 < M → ∀ w, (∀ u, q*C w ≤ p*C u) →
    ((∃ d, r*Star.errors A d ≤ m) → q*(1421*r*C w) ≤ p*((95131*r+2842)*M)) ∧
    ((∀ d, r*m ≤ 2*r*Star.errors A d + 2*m) → p*((95131*r+2842)*M) < q*(1421*r*C w)))
end Dense.Bill
namespace Dense.Block
open TSP.Mix TSP.Barrier
theorem profileIdentity {h : ℕ} {x z v : ℝ} (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v) (hb : z*v ≤ 1) :
    (∑ s : Bits h, value x z v s) = count h x z v (enumerate h) := by sorry
end Dense.Block
namespace Dense.Bill
theorem billGap (p q : ℕ) (_hp : q ≤ p) (_hq : 0 < q) (ratio : 95131*p < 96552*q) :
    ∃ r : ℕ, 0 < r ∧ p*(95131*r+2842)+2842*q < q*(96552*r) ∧ ∀ D : ℕ, 0 < D → ∃ K : ℕ, ∀ s ≥ K, 0 < s ∧
      ∃ π : Pairing (s*D), Good π ∧ Thin π r ∧ ∃ W : Star.Port (2*(1421*s*D)) ≃ Port (s*D),
      ∀ {m n : ℕ} (A : Star.XOR m n D), Gap p q r (1421*s) π A W := by sorry
end Dense.Bill
/-! ## Transfer given a realization -/
attribute [local instance high] Zero.ofOfNat0 instPowNat
namespace TSP
variable {X Y : Type}
def total (f : X → Nat) (xs : List X) := (xs.map f).sum
structure Port where (positive selected : Bool)
def signed (positive value : Bool) := if positive then value else !value
def Port.norm (p : Port) := signed p.positive p.selected
def Port.loss (value : Bool) (p : Port) : Nat := if p.norm = value then 0 else 1
def minority (ps : List Port) := min (total (Port.loss true) ps) (total (Port.loss false) ps)
structure Lit (X : Type) where (name : X) (port : Port)
def Lit.before (l : Lit X) := l.port.selected
def Lit.after (σ : X → Bool) (l : Lit X) := signed l.port.positive (σ l.name)
structure Clause (X : Type) where (a b c : Lit X)
def Clause.slots (e : Clause X) := [e.a, e.b, e.c]
def Clause.active (v : Lit X → Bool) (e : Clause X) : Nat := (v e.a).toNat + (v e.b).toNat + (v e.c).toNat
def Clause.bad (v : Lit X → Bool) (e : Clause X) : Nat := if e.active v % 2 = 0 then 1 else 0
structure Wiring (X : Type) where
  (vars : List X) (ports : X → List Port) (eqs : List (Clause X))
  incidence : (eqs.flatMap Clause.slots).Perm (vars.flatMap fun x => (ports x).map (fun p => (⟨x,p⟩ : Lit X)))
def Wiring.rawBad (w : Wiring X) := total (Clause.bad Lit.before) w.eqs
def Wiring.violations (w : Wiring X) (σ : X → Bool) := total (Clause.bad (Lit.after σ)) w.eqs
structure Equation where (h a s : Nat) (hh : h ≤ 3) (hs : 1 ≤ s) (ht : s ≤ 2) (parity : (h+s)%2 = 0)
/-- Checker count per equation is A/H. -/
structure Density where (A H : Nat) (pos : 0 < H)
def Density.star : Density := ⟨12, 1, by decide⟩
def Density.tree : Density := ⟨10, 1, by decide⟩
def Density.mixture : Density := ⟨393, 40, by decide⟩
def Density.weighted : Density := ⟨1287, 131, by decide⟩
def Density.dense : Density := ⟨27921, 2842, by decide⟩
inductive Model where | star | clique | cubic deriving DecidableEq
def Model.checkBase : Model → Nat | .cubic => 16 | _ => 6
def Model.eqBase : Model → Nat | .star => 8 | .clique => 10 | .cubic => 16
def Model.base (r : Model) (d : Density) := match r with
  | .star => 6*d.A + 8*d.H | .clique => 14*d.A + 12*d.H | .cubic => 16*d.A + 16*d.H
def Model.lift (r : Model) (J m : Nat) := match r with | .clique => 8*J + 2*m | _ => 0
structure Row (r : Model) where
  (e : Equation) (edges : Nat)
  degree : match r with
    | .star => 6 ≤ edges + e.h + 2 * e.a | .clique => 6 + e.s % 2 ≤ 2 * edges + e.h + 2 * e.a | .cubic => 12 ≤ 2 * edges + e.h + 2 * e.a + e.s
def Row.charge {r : Model} (z : Row r) : Nat := match r with
  | .star => z.edges + z.e.h + 2*z.e.s + 4*z.e.a | .clique => 2*z.edges + z.e.h + 3*z.e.s + 4*z.e.a
  | .cubic => 2*z.edges + z.e.h + 4*z.e.a + (if z.e.s = 1 then 5 else 8)
structure Ledger (r : Model) (w : Wiring X) (Y : Type) (d : Density := .tree) where
  (groups : X → List Y)
  (checkCost mix : Y → Nat) (localCost : ∀ c, r.checkBase + 2 * mix c ≤ checkCost c) (amp : ∀ x ∈ w.vars, minority (w.ports x) ≤ total mix (groups x))
  (count : d.H * (w.vars.flatMap groups).length = d.A * w.eqs.length) (rows : List (Row r))
  (active : rows.map (fun z => z.e.h) = w.eqs.map (Clause.active Lit.before))
def Ledger.bill {r : Model} {w : Wiring X} {d : Density} (l : Ledger r w Y d) := total l.checkCost (w.vars.flatMap l.groups) + total Row.charge l.rows +
    r.lift (w.vars.flatMap l.groups).length w.eqs.length
inductive Family where | metric | graphic | subcubic | two | twoSubcubic deriving DecidableEq
def Family.base (f : Family) (d : Density) := match f with
  | .metric => Model.star.base d | .graphic => Model.clique.base d | .subcubic => Model.cubic.base d | .two => 402*d.H | .twoSubcubic => 410*d.H
structure Metric where
  (n : Nat) (size : 3 ≤ n) (d : Fin n → Fin n → Nat) (diag : ∀ i j, d i j = 0 ↔ i = j) (symm : ∀ i j, d i j = d j i)
  (triangle : ∀ i j k, d i k ≤ d i j + d j k)
namespace Metric
def graphic (g : Metric) : Prop := ∀ i j, i ≠ j → ∃ z, g.d i z = 1 ∧ g.d i j = 1 + g.d z j
def maxUnitDegree (g : Metric) (k : Nat) : Prop := ∀ i, ((List.finRange g.n).filter (fun j => g.d i j == 1)).length ≤ k
def two (g : Metric) : Prop := ∀ i j, g.d i j ≤ 2
def fits (g : Metric) : Family → Prop
  | .metric => True | .graphic => g.graphic ∧ g.maxUnitDegree 4 | .subcubic => g.graphic ∧ g.maxUnitDegree 3 | .two => g.two ∧ g.maxUnitDegree 4
  | .twoSubcubic => g.two ∧ g.maxUnitDegree 3
def along (g : Metric) (finish : Option (Fin g.n)) : Fin g.n → List (Fin g.n) → Nat
  | i, [] => match finish with | none => 0 | some j => g.d i j
  | i, j :: js => g.d i j + along g finish j js
end Metric
structure Target (kind : Family) (path : Bool) where
  (g : Metric) (ok : g.fits kind) (ends : Option (Fin g.n × Fin g.n)) (mode : ends.isSome = path)
  (distinct : ∀ s t, ends = some (s,t) → s ≠ t)
variable {kind : Family} {path : Bool}
structure Tour (t : Target kind path) where
  (order : List (Fin t.g.n)) (visits : order.Perm (List.finRange t.g.n))
  (respects : ∀ i j, t.ends = some (i,j) → order.head? = some i ∧ order.getLast? = some j)
def Tour.cost {t : Target kind path} (walk : Tour t) : Nat := match walk.order with
  | [] => 0 | i :: tail => t.g.along (if path then none else some i) i tail
structure Source (X : Type) where (eqs : List (Clause X)) (nonempty : 0 < eqs.length)
namespace Source
def m (s : Source X) := s.eqs.length
def unsat (s : Source X) (σ : X → Bool) := total (Clause.bad (Lit.after σ)) s.eqs
def Yes (s : Source X) (k : Nat) : Prop := ∃ σ, 42*k*s.unsat σ ≤ s.m
def No (s : Source X) (k : Nat) : Prop := ∀ σ, 21*k*s.m ≤ 42*k*s.unsat σ + s.m
end Source
/-- The order readout pays either through local costs or through jump deficits. -/
inductive Evidence (w : Wiring X) (D charge : Nat) (d : Density := .tree) : Prop where
  | ledger {r : Model} {Y : Type} (l : Ledger r w Y d)
      (base : D = r.base d) (paid : l.bill ≤ charge)
  | jumps (mixed : X → Nat) (j dc de ds v : Nat)
      (amp : ∀ x ∈ w.vars, minority (w.ports x) ≤ mixed x)
      (check : total mixed w.vars ≤ dc) (eq : w.rawBad ≤ de + ds)
      (deficit : dc + de + ds ≤ 2*j) (base : D*w.eqs.length = d.H*(4*v))
      (paid : 4*(v+j) ≤ charge)
structure Readout (s : Source X) (D : Nat) (d : Density := .tree) where
  (w : Wiring X)
  (size : w.eqs.length = s.m) (same : ∀ σ, w.violations σ = s.unsat σ) (charge : Nat) (paid : Evidence w D charge d)
structure Encode.Trace (f : Family) (m u : Nat) (d : Density := .tree) where
  (pieces short marked : Nat)
  (longs : List Nat) (g : Nat) (long : ∀ l ∈ longs, g ≤ l) (capacity : longs.sum ≤ 2*m)
  (parts : pieces ≤ (if f = .two ∨ f = .twoSubcubic then 7 else 1)*u + short + marked + longs.length) (raw : Nat)
  localBound : d.H * raw ≤ f.base d*m + d.H * (match f with
    | .metric => 2 | .graphic => 6 | .subcubic => 26 | _ => 0) * u
  (joined bridgeLoss : Nat) (connect : joined ≤ raw + 4*pieces + bridgeLoss)
/-- The maps and budgets of the conditional transfer theorem. -/
structure Realization (s : Source X) (f : Family) (path : Bool) (k : Nat) (d : Density := .tree) where
  (target : Target f path) (rate units : Nat) (rate_pos : 0 < rate) (units_pos : 0 < units)
  (route : (X → Bool) → Tour target) (trace : ∀ σ, Encode.Trace f s.m (s.unsat σ) d)
  smallComponents : ∀ σ, k * (rate * (4*((trace σ).short + (trace σ).marked + (trace σ).longs.length) + (trace σ).bridgeLoss)) ≤ rate*s.m
  realize : ∀ σ, units*(route σ).cost ≤ rate*(trace σ).joined
  read : Tour target → Readout s (f.base d) d
  project : ∀ t, k*(rate*(read t).charge) ≤ k*(units*t.cost) + rate*s.m
def precision (p q : Nat) (d : Density := .tree) := 2*d.H*p + 2*d.H*q + 1
def Realization.accept {f : Family} {s : Source X} {k : Nat} {d : Density} (g : Realization s f path k d) (p q : Nat) (o : Tour g.target) : Bool :=
  decide (q * (k * (d.H * (g.units * o.cost))) ≤ p * ((k * f.base d + 2*d.H) * (g.rate*s.m)))
end TSP
namespace TSP.Mixed
def limit (d : Density) (f : Family) (p q : Nat) : Prop := 0 < f.base d ∧ q * (f.base d + d.H) = p * f.base d
theorem decision (d : Density) (f : Family) (path : Bool) (p q : Nat)
    (ratio : p * f.base d < q * (f.base d + d.H)) {X : Type} (s : Source X)
    (g : Realization s f path (precision p q d) d) (o : Tour g.target)
    (approx : ∀ u : Tour g.target, q * o.cost ≤ p * u.cost) : (s.Yes (precision p q d) → g.accept p q o = true) ∧
    (s.No (precision p q d) → g.accept p q o = false) := by sorry
theorem ratios : limit .star .metric 81 80 ∧ limit .star .graphic 181 180 ∧
    limit .star .subcubic 209 208 ∧ limit .star .two 403 402 ∧ limit .star .twoSubcubic 411 410 ∧
    limit .tree .metric 69 68 ∧ limit .tree .graphic 153 152 ∧ limit .tree .subcubic 177 176 ∧
    limit .mixture .metric 1359 1339 ∧ limit .mixture .graphic 3011 2991 ∧ limit .mixture .subcubic 871 866 ∧
    limit .weighted .metric 8901 8770 ∧ limit .weighted .graphic 19721 19590 ∧ limit .weighted .subcubic 22819 22688 ∧
    limit .dense .metric 96552 95131 ∧ limit .dense .graphic 30560 30357 ∧
    limit .dense .subcubic 247525 246104 := by sorry
end TSP.Mixed
/-! ## The density bound for the parity framework -/
namespace TSP.Parity
variable {p n : ℕ} (e : Fin p → Fin p → ℕ) (f : Fin p → Fin n → ℕ)
def Minority : Prop := ∀ (t : Fin p → Fin p → ℕ) (S : Finset (Fin n)) (l : Fin p → ℕ), (∀ x y, t x y = t y x) → (∀ x y, t x y ≤ e x y) → (∀ x, l x ≤ 1) →
    let w := fun x => l x + ((∑ y, t x y) + ∑ i ∈ S, f x i)
    (∀ x, Even (w x)) → min (∑ x, l x) (p - ∑ x, l x) ≤ #{x | w x = 2}
def touch (x : Fin p) := univ.filter fun i => 0 < f x i
def boundary (x y : Fin p) := e x y + ∑ i ∈ touch f x, f y i
def ends (a : Fin p × Fin p) : Finset (Fin p) := {a.1, a.2}
def Packing (Q : Finset (Fin p × Fin p)) : Prop := (∀ a ∈ Q, a.1 ≠ a.2 ∧ 2 ≤ boundary e f a.1 a.2) ∧ (Q : Set _).Pairwise fun a b =>
    Disjoint (ends a) (ends b) ∧ Disjoint (touch f a.1) (touch f b.1)
theorem frameworkBound (s : Fin n → ℕ) (b : ℕ) (hp : 8 ≤ p)
    (sym : ∀ x y, e x y = e y x)
    (row : ∀ x, (∑ y, e x y) + ∑ i, f x i = 3)
    (capacity : ∀ i, (∑ x, f x i) ≤ 2 * s i + 2)
    (good : Minority e f) (pack : ∀ Q, Packing e f Q → #Q ≤ b) :
    let a := ((p + ∑ i, s i : ℕ) : ℝ) / p; let δ := (48 + 20 * (b : ℝ)) / p
    3 * p ≤ 2 * (p + ∑ i, s i) + 48 + 20 * b ∧ 3/2 ≤ a + δ/2 ∧ 1 + 1/(18*a+8) ≤ 36/35 + δ/100 := by sorry
structure PortGraph (V : Type) [Fintype V] where
  (edges : V → V → ℕ) (ports : V → ℕ) (symm : ∀ x y, edges x y = edges y x) (loopless : ∀ x, edges x x = 0)
  (degree : ∀ x, ports x + (∑ y, edges x y) = 4)
namespace PortGraph
variable {V : Type} [Fintype V] (G : PortGraph V)
def count := ∑ v, G.ports v
def Good : Prop := ∀ (t : V → V → ℕ) (l : V → ℕ), (∀ x y, t x y = t y x) → (∀ x y, t x y ≤ G.edges x y) → (∀ x, l x ≤ G.ports x) →
    let w := fun x => l x + ∑ y, t x y
    (∀ x, Even (w x)) → min (∑ x, l x) (G.count - ∑ x, l x) ≤ #{x | w x = 2}
def simple (S : Finset V) : SimpleGraph S where
  Adj x y := 0 < G.edges x y
  symm := ⟨fun x y h => (G.symm x y) ▸ h⟩
  loopless := ⟨fun x => by simp [G.loopless]⟩
def Cyclic (S : Finset V) : Prop := (∃ x ∈ S, ∃ y ∈ S, 2 ≤ G.edges x y) ∨ ∃ x : S, ∃ c : (G.simple S).Walk x x, c.IsCycle
def PackingBound (b : ℕ) : Prop := ∀ Q : Finset (Finset V), (∀ R ∈ Q, G.Cyclic R) → (Q : Set (Finset V)).PairwiseDisjoint id → Q.card ≤ b
end PortGraph
end TSP.Parity
namespace TSP.Parity.PortGraph
open Filter Topology
theorem graphBound {V : Type} [Fintype V] (G : PortGraph V) (b : ℕ)
    (hp : 8 ≤ G.count) (good : G.Good) (bound : G.PackingBound b) :
    let a := (Fintype.card V : ℝ) / G.count; let δ := (48 + 20 * (b : ℝ)) / G.count
    3 * G.count ≤ 2 * Fintype.card V + 48 + 20 * b ∧ 3/2 ≤ a + δ/2 ∧ 1 + 1/(18*a+8) ≤ 36/35 + δ/100 := by sorry
theorem graphCeiling {V : ℕ → Type} [∀ j, Fintype (V j)] (G : ∀ j, PortGraph (V j))
    (B : ℕ → ℕ) (good : ∀ j, (G j).Good) (bound : ∀ j, (G j).PackingBound (B j))
    (large : Tendsto (fun j => (G j).count) atTop atTop)
    (thin : Tendsto (fun j => (B j : ℝ) / (G j).count) atTop (𝓝 0)) :
    let a := fun j => (Fintype.card (V j) : ℝ) / (G j).count
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, 3/2 - ε ≤ a j) ∧
      limsup (fun j => 1 + 1 / (18 * a j + 8)) atTop ≤ 36/35 := by sorry
end TSP.Parity.PortGraph
/-! ## Integer metric gaps for tours and prescribed paths
`Board.Reduction` gives the cost gap for some shape and signing. `Board.Balanced` tests the supplied load without tying it to edge ends or ports.
The tree block layouts and two incidences of each sign at every vertex are properties of the proof witnesses. -/
namespace Board
open Journey
variable {V E P : Type} {k n m l D : ℕ}
structure Shape (V E P : Type) where (left right : E → V) (port : P → V) (load : (E ⊕ P → ℕ) → V → ℕ)
variable {G : Shape V E P}
def Balanced (G : Shape V E P) (s : E ⊕ P → Bool) := ∀ (b : Bool) v, G.load (fun e => (s e == b).toNat) v = 2
structure Signed (G : Shape V E P) (k : ℕ) where
  (sign : E ⊕ P → Bool) (slots : Star.Port k ≃ P)
  (polarity : ∀ q, sign (.inr (slots q)) = q.1) (balanced : Balanced G sign)
abbrev Rails (n : ℕ) (E P : Type) := Fin n × (E ⊕ P)
abbrev Bundle (n m : ℕ) (V : Type) := (Fin n × V × Bool) ⊕ (Fin m × Star.I) ⊕ Fin m
abbrev Joint (n m : ℕ) (V : Type) := Option (Bundle n m V)
abbrev City (n m l : ℕ) (V : Type) := Site (Joint n m V) (Bundle n m V) l
abbrev Road (n m l : ℕ) (V E P : Type) := Segment (Rails n E P) (Bundle n m V) l
def node (x : Fin n) (v : V) (b : Bool) : Joint n m V := some (.inl (x,v,b))
def literal (p : Fin m × Star.I) : Joint n m V := some (.inr (.inl p))
def center (i : Fin m) : Joint n m V := some (.inr (.inr i))
def root : City n m l V := .inl none
def beginAt (T : Signed G k) (x : Fin n) : E ⊕ P → Joint n m V
  | .inl i => node x (G.left i) (T.sign (.inl i)) | .inr p => node x (G.port p) (T.sign (.inr p))
def far (T : Signed G k) (F : Star.Formula m n k) (x : Fin n) : E ⊕ P → Joint n m V
  | .inl i => node x (G.right i) (T.sign (.inl i)) | .inr p => literal (F.symm (x,T.slots.symm p))
def pathStart : Bundle n m V → Joint n m V
  | .inl (x,v,_) => node x v true | .inr (.inl p) => literal p | .inr (.inr i) => center i
def pathEnd : Bundle n m V → Joint n m V
  | .inl (x,v,_) => node x v false | .inr (.inl p) => center p.1 | .inr (.inr _) => none
def pathWeight : Bundle n m V → ℕ | .inl _ => 2 | .inr (.inl _) => 1 | .inr (.inr _) => 2
def frame (T : Signed G k) (F : Star.Formula m n k) (l : ℕ) : Mesh (Joint n m V) (Rails n E P) (Bundle n m V) where
  rail := ⟨fun e => beginAt T e.1 e.2, fun e => far T F e.1 e.2,fun _ => 2*(l+1), fun _ => Nat.mul_pos (by decide) (Nat.succ_pos _)⟩
  path := ⟨pathStart,pathEnd,pathWeight,by rintro (a|b|c) <;> exact Nat.zero_lt_succ _⟩
def graph (T : Signed G k) (F : Star.Formula m n k) (l : ℕ) :
    Net (City n m l V) (Road n m l V E P) := subdivide (frame T F l) l
def Separates {X : Type} (p q H U : ℕ) (yes no : Prop) (visit : X → Prop) (pay : X → ℕ) :=
  (yes → ∃ o, visit o ∧ H * pay o ≤ U) ∧ (no → ∀ o, visit o → p*U < q*(H*pay o)) ∧ ∀ o, visit o → (∀ u, visit u → q * pay o ≤ p * pay u) →
    (yes → q*(H*pay o) ≤ p*U) ∧ (no → p*U < q*(H*pay o))
variable [Fintype V] [Fintype E] [Fintype P] [DecidableEq V] [DecidableEq E] [DecidableEq P]
def Output (p q H A B l t : ℕ) (T : Signed G (2*(t*D))) (I : Star.XOR m n D) :=
  let r := l+1; let M := 4*t*m; let U := (A*r+B)*M; let yes := ∃ d, r*Star.errors I d ≤ m; let no := ∀ d, r*m ≤ 2*r*Star.errors I d + 2*m
  let d := matrix (graph T (Star.balanceXOR I t) l) (Star.rounds M r); let x : City n M l V := root
  Metric d ∧ Metric (terminal d x) ∧ Fintype.card (City n M l V) ≤ 1+28*r*M ∧ 2*Fintype.card (Road n M l V E P) ≤ (51+56*r)*M ∧
  Separates p q H U yes no (Tour x) (fun o => fare d x o x) ∧ Separates p q H U yes no (Path (some x) none) (fun o => fare (terminal d x) (some x) o none)
def Reduction (p q H A B : ℕ) : Prop := ∃ l : ℕ, 4 < l+1 ∧ ∀ D : ℕ, 0 < D → ∀ N : ℕ, ∃ t : ℕ, N < t ∧
    ∃ (V E P : Type) (_ : Fintype V) (_ : Fintype E) (_ : Fintype P)
      (_ : DecidableEq V) (_ : DecidableEq E) (_ : DecidableEq P)
      (G : Shape V E P) (T : Signed G (2*(t*D))), ∀ {m n : ℕ}, 0 < m → ∀ I : Star.XOR m n D, Output p q H A B l t T I
end Board
namespace Dense.Tree
theorem mixedTours (p q : ℕ) (_hp : q ≤ p) (_hq : 0 < q) (ratio : 95131*p < 96552*q) :
    Board.Reduction p q 1421 95131 2845 := by sorry
theorem ratio68 : Board.Reduction 68 67 1421 95131 2845 := by sorry
end Dense.Tree
namespace Weighted
open Journey Board
variable {X : Type} {N : ℕ} (e : X ≃ Fin N)
def offset (x y : X) : ℕ := ((e x).val - (e y).val) + ((e y).val - (e x).val)
def distance [DecidableEq X] (L : ℕ) (d : X → X → ℕ) (a b : X × X) : ℕ := L*d a.1 b.1 + if a.1 = b.1 then offset e a.2 b.2
    else 2*N + offset e a.2 b.1 + offset e b.2 a.1
def Adj (a b : X × X) : Prop := (a.1 = b.1 ∧ offset e a.2 b.2 = 1) ∨ (a.1 ≠ b.1 ∧ a.2 = b.1 ∧ b.2 = a.1)
def Realizes {Y : Type} (A : Y → Y → Prop) (D : Y → Y → ℕ) : Prop := Metric D ∧ (∀ x, ¬A x x) ∧ (∀ x y, A x y → A y x) ∧
    (∀ x, ∃ S : Finset Y, S.card ≤ 3 ∧ ∀ y, A x y → y ∈ S) ∧ ∀ x y, x ≠ y → ∃ z, A x z ∧ D x y = D x z + D z y
def extra (n : ℕ) := (n+1)*((n+1)*n+4*n)
def scale (p H N : ℕ) := p * (H * extra N) + 1
variable [Fintype X] [DecidableEq X] {p q H U : ℕ} {yes no : Prop} {d : X → X → ℕ} {x : X}
theorem degreeThree (e : X ≃ Fin N) (hd : Metric d)
    (gap0 : Separates p q H U yes no (Tour x) (fun o => fare d x o x)) (y : X) (ne : x ≠ y) :
    let L := scale p H N; let D := distance e L d; let V := L*U + H*extra N
    Realizes (Adj e) D ∧ Separates p q H V yes no (Tour (x,x)) (fun o => fare D (x,x) o (x,x)) ∧
    Separates p q H V yes no (Path (x,x) (x,y)) (fun o => fare D (x,x) o (x,y)) := by sorry
end Weighted
namespace Single
theorem singleTours (p q : ℕ) (_hp : q ≤ p) (_hq : 0 < q) (ratio : 68*p < 69*q) :
    Board.Reduction p q 1 68 4 := by sorry
end Single
/-! ## Unit graphs, two distances and affine rescaling -/
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 2500000
namespace Star
def dual (l : ℕ) : (Fin l × Bool) ≃ Fin (2*l) := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
end Star
namespace Weighted
def Order {X : Type} (s t : X) (o : List X) := o.Nodup ∧ s ∉ o ∧ t ∉ o ∧ ∀ v, v = s ∨ v = t ∨ v ∈ o
end Weighted
namespace Routing
attribute [local instance high] NPow.toPow
open Star
variable {n m k : ℕ}
def Aligned (F F' : Formula m n k) := ∀ x, ((F x).1,(F x).2.1) = ((F' x).1,(F' x).2.1)
def allowance (n k B m g : ℕ) := n*(k/B) + 8*5^(2*g)*n + 2*m/g
end Routing
namespace Board
variable {V E P : Type} {k n : ℕ} {G : Shape V E P}
abbrev Pin (E P : Type) := (E × Bool) ⊕ P
def line : Pin E P → E ⊕ P
  | .inl (i,_) => .inl i | .inr p => .inr p
def owner (G : Shape V E P) : Pin E P → V
  | .inl (i,b) => if b then G.left i else G.right i | .inr p => G.port p
structure Sockets (T : Signed G k) where
  (atPin : Pin E P ≃ (V × Bool × Bool)) (vertex : ∀ i, (atPin i).1 = owner G i)
  (sign : ∀ i, (atPin i).2.1 = T.sign (line i))
end Board
namespace UnitNet
open Journey
variable {X E : Type}
def Adj (G : Net X E) (x y : X) := ∃ e, (G.a e = x ∧ G.b e = y) ∨ (G.b e = x ∧ G.a e = y)
variable [DecidableEq X]
open scoped Classical in
def two (G : Net X E) (x y : X) : ℕ := if x = y then 0 else if Adj G x y then 1 else 2
end UnitNet
namespace Star.BoardModel
variable {k B : ℕ}
abbrev Edge (k : ℕ) := (Bool × Fin k × I) ⊕ Stub k
abbrev Line (k : ℕ) := Edge k ⊕ Port k
def left : Edge k → V k
  | .inl (b,i,_) => c b i | .inr s => leaf true s
def right (π : Pairing k) : Edge k → V k
  | .inl (b,i,j) => (b,i,some j) | .inr s => leaf false (π s)
def spoke (b : Bool) (i : Fin k) (j : I) : Line k := .inl (.inl (b,i,j))
def stub (π : Pairing k) (b : Bool) (i : Fin k) (j l : I) : Line k := .inl (.inr (if b then (i,j,l) else π.symm (i,j,l)))
def load (π : Pairing k) (f : Line k → ℕ) : V k → ℕ
  | (b,i,none) => f (.inr (b,i)) + ∑ j, f (spoke b i j) | (b,i,some j) => f (spoke b i j) + ∑ l, f (stub π b i j l)
def shape (π : Pairing k) : Board.Shape (V k) (Edge k) (Port k) := ⟨left,right π,fun p => c p.1 p.2,load π⟩
def sign (T : Template k) : Line k → Bool
  | .inl (.inl (b,i,j)) => (T.signs b).spoke i j | .inl (.inr s) => readBit (T.signs true).stub s | .inr p => atPort T.signs p
theorem stub_sign (T : Template k) (b : Bool) (i : Fin k) (j l : I) :
    sign T (stub T.π b i j l) = (T.signs b).stub i j l := by
  cases b
  · simp only [sign,stub,Bool.false_eq_true,↓reduceIte,T.common _,Equiv.apply_symm_apply]; rfl
  rfl
theorem sign_balanced (T : Template k) : Board.Balanced (shape T.π) (sign T) := by
  have h : ∀ (v : Bool) (t : Triple), v.toNat + count3 t = 2 → ∀ b : Bool, (v == b).toNat + count3 (fun j => t j == b) = 2 := by decide
  rintro b ⟨d,i,_|j⟩
  · simp only [shape,load,Fin.sum_univ_three]
    exact h _ _ ((T.balanced d).1 i) b
  simp only [shape,load,Fin.sum_univ_three,stub_sign]
  exact h _ _ ((T.balanced d).2.1 i j) b
def signing (T : Template k) : Board.Signed (shape T.π) k where
  sign := sign T
  slots := T.slots
  polarity := T.polarity
  balanced := sign_balanced T
end Star.BoardModel
namespace Fixture
open Journey Weighted UnitNet
structure Box (I : Type) (c e : ℕ) where (link : Fin e → Fin c × Fin c) (port : I → Fin c)
abbrev Check (c e : ℕ) := Box (Bool × Bool) c e
abbrev Row (c e : ℕ) := Box (Option Star.I) c e
abbrev Stem (c e : ℕ) := Box Bool c e
def clique : Row 4 6 where
  link := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  port := fun j => j.elim 3 Fin.castSucc
def cubic : Row 6 7 where
  link := ![(0,1),(0,5),(1,4),(2,4),(2,5),(3,4),(3,5)]
  port := fun j => j.elim 3 (fun i => i.castSucc.castSucc.castSucc)
def middle : Stem 1 0 where
  link := Fin.elim0
  port := fun _ => 0
def ringCheck : Check 6 6 where
  link := ![(0,2),(2,3),(3,1),(0,4),(4,5),(5,1)]
  port := fun i => if i.1 then 0 else 1
def street : Stem 4 3 where
  link := ![(0,1),(1,2),(2,3)]
  port := fun b => if b then 0 else 3
def checker : Check 8 9 where
  link := ![(0,4),(4,2),(2,5),(5,6),(6,3),(3,7),(7,1),(0,6),(1,5)]
  port := fun u => if u.1 then (if u.2 then 1 else 0) else (if u.2 then 3 else 2)
variable {X : Type} {d n m r u : ℕ}
def precision (p q H : ℕ) := 2*H*(p+q)+1
def Test (p q D H U k m : ℕ) (yes no : Prop) (cost : X → X → ℕ) (x y : X) :=
  Board.Separates p q (k*H*U) ((k*D+2*H)*m) yes no (Order x y) (fun l => fare cost x l y)
def Graphic (d : X → X → ℕ) := ∀ x y, x ≠ y → ∃ z, d x z = 1 ∧ d x y = 1 + d z y
def Degree {X : Type} (dist : X → X → ℕ) (len b : ℕ) := ∀ v, ∃ A : Finset X, A.card ≤ b ∧ ∀ y, dist v y = len → y ∈ A
def PairTest {X : Type} [Fintype X] (p q D b K m : ℕ) (Y N : Prop) (dist : X → X → ℕ) := Metric dist ∧ (∀ x y, dist x y ≤ 2) ∧ Degree dist 1 b ∧
  4*Fintype.card X = D*m ∧ 3 ≤ Fintype.card X ∧ ∀ x y, Test p q D 1 4 K m Y N dist x y
def baseline (A J r m : ℕ) := A*J+(2*r+4)*m
section
open Board
variable {V E P L : Type} {n m k c r s e u h : ℕ} {G : Shape V E P} {T : Signed G k} {F : Star.Formula m n k}
abbrev City (n m c r s : ℕ) (V L : Type) := (Fin n × V × Fin c) ⊕ (Fin m × Fin r) ⊕ (L × Fin s)
abbrev Road (n m e u h : ℕ) (V E P L : Type) := Rails n E P ⊕ Fin m ⊕ (Fin n × V × Fin e) ⊕ (Fin m × Fin u) ⊕ (L × Fin h)
def check (x : Fin n) (v : V) (j : Fin c) : City n m c r s V L := .inl (x,v,j)
def row (i : Fin m) (j : Fin r) : City n m c r s V L := .inr (.inl (i,j))
def stem (l : L) (j : Fin s) : City n m c r s V L := .inr (.inr (l,j))
structure Wiring (T : Signed G k) (F : Star.Formula m n k) (L : Type) where (pin : Sockets T) (dup : (L × Bool) ≃ Fin m)
namespace Wiring
variable (w : Wiring T F L) (C : Check c e) (R : Row r u) (S : Stem s h)
def contact (x : Fin n) (i : Pin E P) : City n m c r s V L := check x (w.pin.atPin i).1 (C.port (w.pin.atPin i).2)
def literal (p : P) (x : Fin n) := F.symm (x,T.slots.symm p)
def link : Road n m e u h V E P L → City n m c r s V L × City n m c r s V L
  | .inl (x,.inl i) => (w.contact C x (.inl (i,true)),w.contact C x (.inl (i,false))) | .inl (x,.inr p) =>
    let a := literal (F:=F) (T:=T) p x
    (w.contact C x (.inr p),row a.1 (R.port (some a.2)))
  | .inr (.inl i) => (row i (R.port none),stem (w.dup.symm i).1 (S.port (w.dup.symm i).2))
  | .inr (.inr (.inl (x,v,j))) => (check x v (C.link j).1,check x v (C.link j).2)
  | .inr (.inr (.inr (.inl (i,j)))) => (row i (R.link j).1,row i (R.link j).2)
  | .inr (.inr (.inr (.inr (l,j)))) => (stem l (S.link j).1,stem l (S.link j).2)
def graph : Net (City n m c r s V L) (Road n m e u h V E P L) := ⟨fun j => (w.link C R S j).1,fun j => (w.link C R S j).2,fun _ => 1,fun _ => Nat.zero_lt_one⟩
def budget (A B J r m b : ℕ) := baseline A J r m + (B+4)*m + 4*b
variable [Fintype V] [Fintype E] [Fintype P] [Fintype L] [DecidableEq V] [DecidableEq L] [DecidableEq E] [DecidableEq P]
def Output (C : Check c e) (R : Row r u) (p q A B D H K b M : ℕ) (yes no : Prop) :=
  let t := budget A B (Fintype.card V*n) r m b; let d := matrix (w.graph C R street) t
  Metric d ∧ Graphic d ∧ Degree d 1 M ∧ Fintype.card (City n m c r 4 V L) ≤ 90*m ∧ t ≤ 250*m ∧ (∃ x y, x ≠ y ∧ d x y = 1) ∧
  ∀ x y, d x y ≤ 1 → Test p q D H 2 K m yes no d x y
end Wiring
end
def block (K : ℕ) := 24*K
abbrev Couple (m t : ℕ) := Fin m × Fin t × Bool × Bool
def duplication (m t : ℕ) : (Couple m t × Bool) ≃ Fin (4*(2*t)*m) where
  toFun a := (Star.locate m (2*t)).symm (a.1.1,Star.dual t (a.1.2.1,a.2),a.1.2.2)
  invFun i :=
    let a := Star.locate m (2*t) i; let b := (Star.dual t).symm a.2.1
    ((a.1,b.1,a.2.2),b.2)
  left_inv := by intro a; simp
  right_inv := by intro a; simp
def yes (A : Star.XOR m n d) (K : ℕ) := ∃ a, 42*K*Star.errors A a ≤ m
def no (A : Star.XOR m n d) (K : ℕ) := ∀ a, 21*K*m ≤ 42*K*Star.errors A a + m
open Star.BoardModel in
def JumpReduction (p q b : ℕ) (R : Row r u) :=
  let K := precision p q 1
  ∀ d, 0 < d → ∀ N : ℕ, ∃ t > N, ∃ s : Star.Template (2*((2*t)*d)), ∀ {m n}, 0 < m → ∀ A : Star.XOR m n d, ∃ F : Star.Formula (4*(2*t)*m) n (2*((2*t)*d)),
    ∃ w : Wiring (signing s) F (Couple m t), Routing.Aligned F (Star.balanceXOR A (2*t)) ∧ w.dup = duplication m t ∧
      PairTest p q (386+4*r) b K (4*(2*t)*m) (yes A K) (no A K) (two (w.graph checker R middle))
section
open Star
variable {m n d : ℕ}
def splitRows (m l n : ℕ) : Fin (m*l+n) ≃ ((Fin m × Fin l) ⊕ Fin n) := finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))
def linkIndex (d l : ℕ) : ((Fin d × Fin l) ⊕ I) ≃ Fin (d*l+3) := (splitRows d l 3).symm
def move (n : ℕ) (j : I) : Equiv.Perm (Fin n) := if j.val = 2 then finRotate n else Equiv.refl _
def linkSlots (A : XOR m n d) (l : ℕ) : ((Fin m × Fin l) ⊕ Fin n) × I ≃ (Fin n × ((Fin d × Fin l) ⊕ I)) where
  toFun
    | (.inl (i,b),j) => ((A.occ (i,j)).1,.inl ((A.occ (i,j)).2,b)) | (.inr x,j) => (move n j x,.inr j)
  invFun
    | (x,.inl (v,b)) => (.inl ((A.occ.symm (x,v)).1,b),(A.occ.symm (x,v)).2) | (x,.inr j) => (.inr ((move n j).symm x),j)
  left_inv := by rintro ⟨⟨i,b⟩|x,j⟩ <;> simp
  right_inv := by rintro ⟨x,⟨v,b⟩|j⟩ <;> simp
def cyclic (A : XOR m n d) (l : ℕ) : XOR (m*l+n) n (d*l+3) where
  occ := ((Equiv.prodCongr (splitRows m l n) (Equiv.refl _)).trans (linkSlots A l)).trans (Equiv.prodCongr (Equiv.refl _) (linkIndex d l))
  rhs i := (splitRows m l n i).elim (fun q => A.rhs q.1) (fun _ => false)
def padding (K : ℕ) := 252*K
end
variable {V E P : Type} {n m c r e u d : ℕ} {G : Board.Shape V E P}
def GraphicOutput (C : Check c e) (R : Row r u) (p q A B D K M t : ℕ) [Fintype V] [Fintype E] [Fintype P] [DecidableEq V] [DecidableEq E] [DecidableEq P]
    (T : Board.Signed G (2*((2*t)*d))) (I : Star.XOR m n d) (Y N : Prop) := ∃ F : Star.Formula (4*(2*t)*m) n (2*((2*t)*d)), ∃ w : Wiring T F (Couple m t),
    Routing.Aligned F (Star.balanceXOR I (2*t)) ∧ w.dup = duplication m t ∧ w.Output C R p q A B D 2842 K
      (Routing.allowance n (2*((2*t)*d)) (block K) (4*(2*t)*m) (block K)) M Y N
def GraphicReduction (p q A B D M : ℕ) (C : Check c e) (R : Row r u) :=
  let K := precision p q 2842
  ∀ d, 0 < d → ∀ N : ℕ, ∃ t > N, ∃ V E P : Type, ∃ (_ : Fintype V) (_ : Fintype E) (_ : Fintype P)
      (_ : DecidableEq V) (_ : DecidableEq E) (_ : DecidableEq P)
      (G : Board.Shape V E P) (T : Board.Signed G (2*((2*t)*(d*padding K+3)))), ∀ {m n}, 0 < m → ∀ I : Star.XOR m n d,
      GraphicOutput C R p q A B D K M t T (cyclic I (padding K)) (yes I (2*K)) (no I (2*K))
theorem graphicTours (p q : ℕ) (h : 30357*p < 30560*q) :
    GraphicReduction p q 14 6 424998 4 ringCheck clique := by sorry
theorem subcubicTours (p q : ℕ) (h : 246104*p < 247525*q) :
    GraphicReduction p q 16 14 492208 3 checker cubic := by sorry
theorem twoTours (p q : ℕ) (h : 402*p < 403*q) : JumpReduction p q 4 clique := by sorry
theorem twoSubcubicTours (p q : ℕ) (h : 410*p < 411*q) : JumpReduction p q 3 cubic := by sorry
end Fixture
namespace Fixture
open Journey Weighted
variable {X : Type} [DecidableEq X] {cost : X → X → ℕ} {c d b q r K D m : ℕ} {Y N : Prop}
variable [Fintype X]
def stretch (cost : X → X → ℕ) (c d : ℕ) (x y : X) := if x = y then 0 else c*cost x y + d
def Sharp (cost : X → X → ℕ) (c d : ℕ) := ∀ x y z, x ≠ y → y ≠ z → x ≠ z → 2*(c+d)*cost x z ≤ (2*c+d)*(cost x y + cost y z)
theorem scaledTours (hc : 0 < c)
    (h : PairTest (q*c+r*(c+d)) (q*c) D b K m Y N cost) :
    let f := stretch cost c d
    Metric f ∧ Sharp f c d ∧ Degree f (c+d) b ∧ ∀ x y l, Order x y l → (∀ u, Order x y u → q * fare f x l y ≤ (q+r) * fare f x u y) →
      (Y → q*c*(K*1*4*fare cost x l y) ≤ (q*c+r*(c+d))*((K*D+2*1)*m)) ∧ (N → (q*c+r*(c+d))*((K*D+2*1)*m) < q*c*(K*1*4*fare cost x l y)) := by sorry
end Fixture
