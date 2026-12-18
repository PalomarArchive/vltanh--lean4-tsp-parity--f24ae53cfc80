module

public import TSP.Decode

@[expose] public section

/-! Turning an arbitrary RHS into four equivalent unit-RHS clauses. -/
namespace TSP.Balance
variable {X : Type}

structure Original (X : Type) where
  a : X
  b : X
  c : X
  rhs : Bool

def sign (rhs u v : Bool) := xor rhs (xor u v)

def lit (x : X) (positive : Bool) : Lit X := ⟨x, ⟨positive,false⟩⟩

def copy (e : Original X) (u v : Bool) : Clause X :=
  ⟨lit e.a u, lit e.b v, lit e.c (sign e.rhs u v)⟩

def balanced (e : Original X) : List (Clause X) :=
  [copy e false false, copy e false true, copy e true false, copy e true true]

theorem columns (rhs : Bool) :
    [sign rhs false false, sign rhs false true, sign rhs true false, sign rhs true true].count true = 2 ∧
    [sign rhs false false, sign rhs false true, sign rhs true false, sign rhs true true].count false = 2 := by
  cases rhs <;> decide

def cost (σ : X → Bool) (e : Original X) : Nat :=
  if xor (xor (σ e.a) (σ e.b)) (σ e.c) = e.rhs then 0 else 1

theorem truth_table (a b c rhs u v : Bool) :
    (if ((signed u a).toNat + (signed v b).toNat + (signed (sign rhs u v) c).toNat) % 2 = 0
      then 1 else 0 : Nat) =
    (if xor (xor a b) c = rhs then 0 else 1) := by
  revert a b c rhs u v
  decide +kernel

theorem copy_cost (σ : X → Bool) (e : Original X) (u v : Bool) :
    (copy e u v).bad (Lit.after σ) = cost σ e :=
  truth_table (σ e.a) (σ e.b) (σ e.c) e.rhs u v

theorem exact_gap (σ : X → Bool) (es : List (Original X)) :
    total (Clause.bad (Lit.after σ)) (es.flatMap balanced) = 4 * total (cost σ) es := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.flatMap_cons, total_append, ih, total_cons]
    simp only [balanced, total_cons, total_nil, copy_cost]
    omega

theorem duplicate (f : X → Nat) (xs : List X) :
    total f (xs.flatMap fun x => [x,x]) = 2 * total f xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, total_append, ih]
    simp only [total_cons, total_nil]
    omega
end TSP.Balance
