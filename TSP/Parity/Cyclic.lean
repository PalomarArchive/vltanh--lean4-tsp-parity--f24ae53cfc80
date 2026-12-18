module
public import TSP.Parity.Precision
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section
noncomputable section
namespace Fixture
open Finset Star
set_option maxHeartbeats 2000000
variable {m n d l k t K : ℕ}

def Linked (F : Formula m n k) :=
  ∀ z : Fin n → Bool, (∀ i j r, z (F (i,j)).1 = z (F (i,r)).1) → ∀ x y, z x = z y

def splitRows (m l n : ℕ) : Fin (m*l+n) ≃ ((Fin m × Fin l) ⊕ Fin n) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))

def linkIndex (d l : ℕ) : ((Fin d × Fin l) ⊕ I) ≃ Fin (d*l+3) :=
  (splitRows d l 3).symm

def move (n : ℕ) (j : I) : Equiv.Perm (Fin n) :=
  if j.val = 2 then finRotate n else Equiv.refl _

def linkSlots (A : XOR m n d) (l : ℕ) :
    ((Fin m × Fin l) ⊕ Fin n) × I ≃ (Fin n × ((Fin d × Fin l) ⊕ I)) where
  toFun
    | (.inl (i,b),j) => ((A.occ (i,j)).1,.inl ((A.occ (i,j)).2,b))
    | (.inr x,j) => (move n j x,.inr j)
  invFun
    | (x,.inl (v,b)) => (.inl ((A.occ.symm (x,v)).1,b),(A.occ.symm (x,v)).2)
    | (x,.inr j) => (.inr ((move n j).symm x),j)
  left_inv := by rintro ⟨⟨i,b⟩|x,j⟩ <;> simp
  right_inv := by rintro ⟨x,⟨v,b⟩|j⟩ <;> simp

def cyclic (A : XOR m n d) (l : ℕ) : XOR (m*l+n) n (d*l+3) where
  occ := ((Equiv.prodCongr (splitRows m l n) (Equiv.refl _)).trans (linkSlots A l)).trans
    (Equiv.prodCongr (Equiv.refl _) (linkIndex d l))
  rhs i := (splitRows m l n i).elim (fun q => A.rhs q.1) (fun _ => false)

theorem cycle_constant (z : Fin n → Bool) (h : ∀ x, z x = z (finRotate n x)) :
    ∀ x y, z x = z y := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    have a (i : ℕ) (hi : i < n+1) : z ⟨i,hi⟩ = z 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have g := h ⟨i,by omega⟩
        rw [finRotate_of_lt (show i < n by omega)] at g
        exact g.symm.trans (ih _)
    exact fun x y => (a _ x.isLt).trans (a _ y.isLt).symm

theorem linked (A : XOR m n d) (ht : 0 < t) {F : Formula (4*t*(m*l+n)) n (2*(t*(d*l+3)))}
    (h : Routing.Aligned F (balanceXOR (cyclic A l) t)) : Linked F := by
  intro z same
  apply cycle_constant
  intro x
  let i := (locate (m*l+n) t).symm ((splitRows m l n).symm (.inr x),⟨0,ht⟩,true,true)
  have a := same i 0 2
  rw [(Prod.mk.inj (h _)).1,(Prod.mk.inj (h _)).1] at a
  simpa [balanceXOR,wire,i,cyclic,linkSlots,move] using a

theorem cyclic_score (A : XOR m n d) (l : ℕ) (a : Fin n → Bool) :
    l*Star.errors A a ≤ Star.errors (cyclic A l) a ∧
    Star.errors (cyclic A l) a ≤ l*Star.errors A a + n := by
  let extra (x : Fin n) := miss false (fun j => a (move n j x))
  have eq : Star.errors (cyclic A l) a = l*Star.errors A a + ∑ x, extra x := by
    unfold Star.errors
    rw [← Equiv.sum_comp (splitRows m l n).symm,Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp [cyclic,linkSlots,extra,← mul_sum]
  have le : ∑ x, extra x ≤ n := by
    simpa using sum_le_card_nsmul (univ : Finset (Fin n)) extra 1
      (fun x _ => by unfold extra miss;split <;> decide)
  omega

def padding (K : ℕ) := 252*K

theorem pad (A : XOR m n d) (hd : 0 < d) :
    (yes A (2*K) → yes (cyclic A (padding K)) K) ∧
    (no A (2*K) → no (cyclic A (padding K)) K) := by
  have sz := Fintype.card_congr A.occ
  simp [I] at sz
  have le : n ≤ 3*m := by have := Nat.le_mul_of_pos_right n hd;omega
  constructor
  · rintro ⟨a,t⟩
    refine ⟨a,?_⟩
    have h := (cyclic_score A (padding K) a).2
    unfold padding at *
    nlinarith only [Nat.mul_le_mul_left (42*K) h,Nat.mul_le_mul_left (126*K) t,
      Nat.mul_le_mul_left (42*K) le,Nat.zero_le n]
  intro u a
  have h := (cyclic_score A (padding K) a).1
  unfold padding at *
  nlinarith only [Nat.mul_le_mul_left (42*K) h,Nat.mul_le_mul_left (126*K) (u a),
    Nat.mul_le_mul_left (21*K) le,Nat.zero_le n,Nat.zero_le (K*m)]
end Fixture
