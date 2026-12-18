module
public import Parity.Cost
public import Parity.Connect

@[expose] public section
noncomputable section
namespace Star
open Finset
set_option maxHeartbeats 2500000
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

theorem spanning_served {T : Template k} {F : Formula m n k} {w : Flow n m k L}
    (h : Spanning T F w) (x : Fin n) : Served T (w.bits x) (doubles w x) := by
  intro R cl
  by_contra! hh
  let z : Cut n m k := ⟨fun y v _ => decide (y = x ∧ v ∈ R),fun _ => false,fun _ => false⟩
  have hc : NoCrossing T F w z := by
    refine ⟨fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro y e he
    by_cases b : y = x
    · subst y
      have u := he.elim (((closed_iff _ _ _).mp cl).2 e) (fun p => hh e (mem_filter.mpr ⟨mem_univ _,p⟩))
      rcases e with q|⟨d,i,j⟩|e
      · rcases q with ⟨d,i⟩;simp [internal,src,dst] at u; simp [across,z,src,u]
      · simp [internal,src,dst] at u; simp [across,z,src,u]
      · simp [internal,src,dst] at u; simp [across,z,src,u]
    · rcases e with q|⟨d,i,j⟩|e <;> simp [across,z,b]
  obtain ⟨v,hv⟩ := cl.1
  have := (h z hc).1 x v true
  simp [z,hv] at this

theorem spanning_of_served {T : Template k} {F : Formula m n k} {w : Flow n m k L}
    (h : ∀ x, Served T (w.bits x) (doubles w x))
    (c : ∀ x v b, Whole (w.check x v b))
    (a : ∀ p, Whole (w.arm p)) (s : ∀ i, Whole (w.stem i)) : Spanning T F w := by
  rintro z ⟨hc,ha,hs,he⟩
  have zz (i : Fin m) := hs i (s i)
  have zl (p : Fin m × I) : z.literal p = false := (ha p (a p)).trans (zz _)
  have zn (x : Fin n) (v : V k) (b : Bool) : z.node x v b = z.node x v false := by
    cases b
    · rfl
    exact hc x v false (c x v false)
  refine ⟨?_,zl,zz⟩
  intro x v b
  let R := univ.filter (fun y : V k => z.node x y false = true)
  have u (e : Link k) (m : chosen T (w.bits x) e ∨ 0 < w.extra x e) : internal T e R := by
    have p := he x e m
    rcases e with ⟨d,i⟩|⟨d,i,j⟩|e
    · rw [zn] at p
      simp only [src,across,zl] at p
      simp [R,internal,src,dst,p]
    · simp only [src,across] at p
      rw [zn x _ (polarityAt _ _),zn x _ ((T.signs d).spoke i j)] at p
      simp [R,internal,src,dst,p]
    · simp only [src,across] at p
      rw [zn x _ (polarityAt _ _),zn x _ (readBit _ _)] at p
      simp [R,internal,src,dst,p]
  rw [zn]
  by_contra! ne
  have nv : R.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,by simpa using ne⟩⟩
  obtain ⟨e,mem,out⟩ := h x R ((closed_iff _ _ _).mpr ⟨nv,fun e hi => u _ (.inl hi)⟩)
  exact out (u _ (.inr (mem_filter.mp mem).2))

end Star
