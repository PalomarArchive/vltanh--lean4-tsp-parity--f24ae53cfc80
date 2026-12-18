module
public import TSP.Parity.Path
public import TSP.Parity.Bill

@[expose] public section
noncomputable section
namespace Board
open Finset
variable {V E P : Type} {k m n l : ℕ}

/-- Internal edges have two ends. A port has one end in the variable graph. -/
structure Shape (V E P : Type) where
  left : E → V
  right : E → V
  port : P → V
  load : (E ⊕ P → ℕ) → V → ℕ

def Tally [Fintype V] [Fintype E] [Fintype P] (G : Shape V E P) :=
  ∀ (f : E ⊕ P → ℕ) (z : V → ℕ),
    (∑ v, G.load f v * z v) =
      (∑ e, f (.inl e) * (z (G.left e) + z (G.right e))) +
      ∑ p, f (.inr p) * z (G.port p)

def internal (G : Shape V E P) (e : E ⊕ P) (R : Finset V) : Prop :=
  match e with
  | .inl i => G.left i ∈ R ↔ G.right i ∈ R
  | .inr p => G.port p ∉ R

def Closed (G : Shape V E P) (s : E ⊕ P → Bool) (R : Finset V) :=
  R.Nonempty ∧ ∀ e, s e = true → internal G e R

def Served (G : Shape V E P) (s : E ⊕ P → Bool) (D : Finset (E ⊕ P)) :=
  ∀ R, Closed G s R → ∃ e ∈ D, ¬internal G e R

def Sparse (G : Shape V E P) (s : E ⊕ P → Bool) (B bound : ℕ) :=
  ∀ Q : Finset (Finset V), (∀ R ∈ Q, Closed G s R) →
    (Q : Set (Finset V)).PairwiseDisjoint id → B * Q.card ≤ bound

def Balanced (G : Shape V E P) (s : E ⊕ P → Bool) :=
  ∀ (b : Bool) v, G.load (fun e => (s e == b).toNat) v = 2

def Even (G : Shape V E P) (a : E ⊕ P → Bool) :=
  ∀ v, G.load (fun e => (a e).toNat) v % 2 = 0

def mixed [Fintype V] (G : Shape V E P) (a : E ⊕ P → Bool) :=
  ∑ v, if G.load (fun e => (a e).toNat) v = 2 then 1 else 0

def Good [Fintype V] [Fintype P] (G : Shape V E P) :=
  ∀ a, Even G a →
    let d := ∑ p, (a (.inr p)).toNat
    min d (Fintype.card P - d) ≤ mixed G a

structure Signed (G : Shape V E P) (k : ℕ) where
  sign : E ⊕ P → Bool
  slots : Star.Port k ≃ P
  polarity : ∀ q, sign (.inr (slots q)) = q.1
  balanced : Balanced G sign

end Board

namespace Dense.Tree
open Finset
variable {k : ℕ}
abbrev Arm (k : ℕ) := Σ i : Index k, Fin (arms i.2)
abbrev Hub (k : ℕ) := Fin k × (Fin 499 ⊕ (Fin 141 × Bool))
abbrev Vertex (k : ℕ) := Bool × ((Arm k × Bool) ⊕ Arm k ⊕ Hub k)
abbrev Edge (k : ℕ) := Stub k ⊕ (Bool × ((Arm k × Bool) ⊕ Arm k ⊕ (Fin k × Fin 141)))
abbrev Link (k : ℕ) := Edge k ⊕ Bill.Port k

def leaf (b : Bool) (a : Arm k) (j : Bool) : Vertex k := (b,.inl (a,j))
def node (b : Bool) (a : Arm k) : Vertex k := (b,.inr (.inl a))
def hub (b : Bool) (u : Hub k) : Vertex k := (b,.inr (.inr u))
def center : Arm k → Hub k
  | ⟨(g,.inl i),_⟩ => (g,.inl i)
  | ⟨(g,.inr i),j⟩ => (g,.inr (i,decide (3 ≤ j.val)))

def foot (b : Bool) (s : Stub k) : Vertex k :=
  let a := (position k).symm s
  leaf b ⟨a.1,a.2.1⟩ a.2.2.1

def left : Edge k → Vertex k
  | .inl s => foot true s
  | .inr (b,.inl (a,j)) => leaf b a j
  | .inr (b,.inr (.inl a)) => node b a
  | .inr (b,.inr (.inr r)) => hub b (r.1,.inr (r.2,false))

def right (π : Pairing k) : Edge k → Vertex k
  | .inl s => foot false (π s)
  | .inr (b,.inl (a,_)) => node b a
  | .inr (b,.inr (.inl a)) => hub b (center a)
  | .inr (b,.inr (.inr r)) => hub b (r.1,.inr (r.2,true))

def pin (π : Pairing k) (b : Bool) (a : Arm k) (j : Bool) (t : Fin 3) : Link k :=
  let s := position k ⟨a.1,a.2,j,t⟩
  .inl (.inl (if b then s else π.symm s))
def twig (b : Bool) (a : Arm k) (j : Bool) : Link k := .inl (.inr (b,.inl (a,j)))
def branch (b : Bool) (a : Arm k) : Link k := .inl (.inr (b,.inr (.inl a)))
def bridge (b : Bool) (g : Fin k) (i : Fin 141) : Link k := .inl (.inr (b,.inr (.inr (g,i))))
def four (g : Fin k) (i : Fin 499) (j : Fin 4) : Arm k := ⟨(g,.inl i),j⟩
def six (g : Fin k) (i : Fin 141) (j : Fin 6) : Arm k := ⟨(g,.inr i),j⟩

def load (π : Pairing k) (f : Link k → ℕ) : Vertex k → ℕ
  | (b,.inl (a,j)) => f (twig b a j) + ∑ t, f (pin π b a j t)
  | (b,.inr (.inl a)) => f (.inr (b,a)) + f (branch b a) + ∑ j, f (twig b a j)
  | (b,.inr (.inr (g,.inl i))) => ∑ j, f (branch b (four g i j))
  | (b,.inr (.inr (g,.inr (i,d)))) => f (bridge b g i) +
      ∑ j : Fin 3, f (branch b (six g i (if d then ⟨j.val+3,by omega⟩ else ⟨j.val,by omega⟩)))

def shape (π : Pairing k) : Board.Shape (Vertex k) (Edge k) (Bill.Port k) :=
  ⟨left, right π, fun p => node p.1 p.2, load π⟩
end Dense.Tree
