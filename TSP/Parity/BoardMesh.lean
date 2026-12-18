module
public import TSP.Parity.Board

@[expose] public section
noncomputable section
namespace Board
open Journey Finset Star
variable {V E P : Type} {k n m l : ℕ} {G : Shape V E P}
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
  | .inl i => node x (G.left i) (T.sign (.inl i))
  | .inr p => node x (G.port p) (T.sign (.inr p))
def far (T : Signed G k) (F : Formula m n k) (x : Fin n) : E ⊕ P → Joint n m V
  | .inl i => node x (G.right i) (T.sign (.inl i))
  | .inr p => literal (F.symm (x,T.slots.symm p))
def pathStart : Bundle n m V → Joint n m V
  | .inl (x,v,_) => node x v true
  | .inr (.inl p) => literal p
  | .inr (.inr i) => center i
def pathEnd : Bundle n m V → Joint n m V
  | .inl (x,v,_) => node x v false
  | .inr (.inl p) => center p.1
  | .inr (.inr _) => none
def pathWeight : Bundle n m V → ℕ
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def frame (T : Signed G k) (F : Formula m n k) (l : ℕ) :
    Mesh (Joint n m V) (Rails n E P) (Bundle n m V) where
  rail := ⟨fun e => beginAt T e.1 e.2, fun e => far T F e.1 e.2,fun _ => 2*(l+1),
    fun _ => Nat.mul_pos (by decide) (Nat.succ_pos _)⟩
  path := ⟨pathStart,pathEnd,pathWeight,by rintro (a|b|c) <;> exact Nat.zero_lt_succ _⟩
def graph (T : Signed G k) (F : Formula m n k) (l : ℕ) :
    Net (City n m l V) (Road n m l V E P) := subdivide (frame T F l) l

def bit (r : Rails n E P → ℕ) (x : Fin n) (e : E ⊕ P) := decide (r (x,e) % 2 = 1)
def cnt (T : Signed G k) (r : Rails n E P → ℕ) (x : Fin n) (v : V) (b : Bool) :=
  G.load (fun e => if T.sign e = b then r (x,e) % 2 else 0) v
def hit (T : Signed G k) (F : Formula m n k) (r : Rails n E P → ℕ) (p : Fin m × Star.I) :=
  bit r (F p).1 (.inr (T.slots (F p).2))
def legal (T : Signed G k) (F : Formula m n k) (r : Rails n E P → ℕ)
    (c : Bundle n m V → Chain (l+1)) : Prop :=
  (∀ x v b, ((c (.inl (x,v,true))).bit + (c (.inl (x,v,false))).bit +
    cnt T r x v b) % 2 = 0) ∧
  (∀ p, (c (.inr (.inl p))).bit = (hit T F r p).toNat) ∧
  (∀ i, (c (.inr (.inr i))).bit = (∑ j, (c (.inr (.inl (i,j)))).bit) % 2)

variable [Fintype V] [Fintype E] [Fintype P]
def extra (r : Rails n E P → ℕ) (x : Fin n) := univ.filter fun e => 0 < r (x,e) / 2

def cost (T : Signed G k) (F : Formula m n k) (r : Rails n E P → ℕ)
    (c : Bundle n m V → Chain (l+1)) :=
  (∑ x, ((∑ v, (2 * (lengthPaid (c (.inl (x,v,true))) + lengthPaid (c (.inl (x,v,false)))) +
    (l+1)*(cnt T r x v true + cnt T r x v false))) + 4*(l+1)*(∑ e, r (x,e) / 2))) +
  ∑ i, ((∑ j, (lengthPaid (c (.inr (.inl (i,j)))) + (l+1)*(hit T F r (i,j)).toNat)) +
    2*lengthPaid (c (.inr (.inr i))))
end Board
