module
public import TSP.Parity.BoardUpper

@[expose] public section
noncomputable section
namespace Board
open Finset
variable {V E P : Type}
def penalty (G : Shape V E P) (a : E ⊕ P → Bool) (v : V) : ℕ :=
  let i := G.load (fun e => (a e).toNat) v
  if i = 0 ∨ i = 4 then 0 else 1

def Full [Fintype V] [Fintype P] (G : Shape V E P) :=
  ∀ a : E ⊕ P → Bool,
    let d := ∑ p, (a (.inr p)).toNat
    min d (Fintype.card P - d) ≤ ∑ v, penalty G a v
end Board

namespace Star.BoardModel
open Finset
set_option maxHeartbeats 1800000
variable {k B : ℕ}
abbrev Edge (k : ℕ) := (Bool × Fin k × I) ⊕ Stub k
abbrev Line (k : ℕ) := Edge k ⊕ Port k

def left : Edge k → V k
  | .inl (b,i,_) => c b i
  | .inr s => leaf true s
def right (π : Pairing k) : Edge k → V k
  | .inl (b,i,j) => (b,i,some j)
  | .inr s => leaf false (π s)
def spoke (b : Bool) (i : Fin k) (j : I) : Line k := .inl (.inl (b,i,j))
def stub (π : Pairing k) (b : Bool) (i : Fin k) (j l : I) : Line k :=
  .inl (.inr (if b then (i,j,l) else π.symm (i,j,l)))
def load (π : Pairing k) (f : Line k → ℕ) : V k → ℕ
  | (b,i,none) => f (.inr (b,i)) + ∑ j, f (spoke b i j)
  | (b,i,some j) => f (spoke b i j) + ∑ l, f (stub π b i j l)

def shape (π : Pairing k) : Board.Shape (V k) (Edge k) (Port k) :=
  ⟨left,right π,fun p => c p.1 p.2,load π⟩

theorem tally (π : Pairing k) : Board.Tally (shape π) := by
  intro f z
  have eq : (∑ s, f (.inl (.inr s)) * z (leaf false (π s))) =
      ∑ s, f (.inl (.inr (π.symm s))) * z (leaf false s) := by
    rw [← Equiv.sum_comp π (fun s => f (.inl (.inr (π.symm s))) * z (leaf false s))]
    simp
  simp only [shape,Fintype.sum_sum_type,mul_add,sum_add_distrib,right]
  rw [eq]
  simp only [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool,load,spoke,stub,left,
    c,leaf,add_mul,sum_add_distrib,sum_mul,↓reduceIte,Bool.false_eq_true]
  omega

def side (π : Pairing k) (a : Line k → Bool) (b : Bool) : Side k :=
  ⟨fun i => a (.inr (b,i)), fun i j => a (spoke b i j),fun i j l => a (stub π b i j l)⟩

theorem full {π : Pairing k} (good : Good π) : Board.Full (shape π) := by
  intro a
  let s := side π a
  have h := good (s true) (s false) (by intro e; simp [s,readBit,side,stub])
  have eq : ∀ (b : Bool) (t : Triple),
      (if b.toNat + count3 t = 0 ∨ b.toNat + count3 t = 4 then 0 else 1 : ℕ) = mixed b t := by
    decide +kernel
  have r (b : Bool) : (∑ i, ∑ j, Board.penalty (shape π) a (b,i,j)) = M (s b) := by
    unfold M
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_option,cost,← eq]
    simp only [Board.penalty,shape,load,Fin.sum_univ_three,count3,s,side]
    simp only [← eq,count3]
    rfl
  dsimp only
  rw [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_prod_type (f:=Board.penalty (shape π) a),
    Fintype.sum_bool]
  simp only [Fintype.sum_prod_type,r,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  exact h

def sign (T : Template k) : Line k → Bool
  | .inl (.inl (b,i,j)) => (T.signs b).spoke i j
  | .inl (.inr s) => readBit (T.signs true).stub s
  | .inr p => atPort T.signs p

theorem stub_sign (T : Template k) (b : Bool) (i : Fin k) (j l : I) :
    sign T (stub T.π b i j l) = (T.signs b).stub i j l := by
  cases b
  · simp only [sign,stub,Bool.false_eq_true,↓reduceIte,T.common _,Equiv.apply_symm_apply]; rfl
  rfl

theorem sign_balanced (T : Template k) : Board.Balanced (shape T.π) (sign T) := by
  have h : ∀ (v : Bool) (t : Triple), v.toNat + count3 t = 2 → ∀ b : Bool,
      (v == b).toNat + count3 (fun j => t j == b) = 2 := by decide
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

theorem sparse {T : Template k} (thin : Thin T.π B) (v : Bool) :
    Board.Sparse (shape T.π) (fun e => (signing T).sign e == v) B k := by
  intro Q closed dis
  have a : Q ∈ packs T (paintAll v) := by
    classical
    refine mem_filter.mpr ⟨mem_univ _,?_,dis⟩
    intro R hr
    obtain ⟨n,e⟩ := closed R hr
    refine ⟨n,fun b i h => e (.inr (b,i)) (beq_iff_eq.mpr h),
      fun b i j h => e (.inl (.inl (b,i,j))) (beq_iff_eq.mpr h),fun s h => ?_⟩
    exact e (.inl (.inr s)) (beq_iff_eq.mpr (of_decide_eq_true h))
  exact (Nat.mul_le_mul_left B (le_sup (f:=card) a)).trans (packing_bound thin v)
end Star.BoardModel
