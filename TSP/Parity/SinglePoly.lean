module
public import TSP.Parity.SingleCount

@[expose] public section
noncomputable section
namespace Single
open TSP.Hom TSP.Block TSP.Mix
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000

def Fits (x : ℝ) (n : ℕ) (p : Poly) (w : ℝ) :=
  p.length = n+1 ∧ value 1 x p = w

variable {x z v p q r s : ℝ} {m n i j : ℕ}
theorem Fits.plus' {a b : Poly} (h : Fits x m a p) (k : Fits x m b q) :
    Fits x m (plus a b) (p+q) := by
  have t := h.1.trans k.1.symm
  exact ⟨(len_plus a b t).trans h.1, by rw [value_plus _ _ _ _ t,h.2,k.2]⟩

theorem Fits.mul' {a b : Poly} (h : Fits x m a p) (k : Fits x n b q) :
    Fits x (m+n) (mul a b) (p*q) :=
  ⟨Bridge.len_mul h.1 k.1, by rw [value_mul,h.2,k.2]⟩

def Pair (x : ℝ) (n : ℕ) (a : Branch) (p q : ℝ) :=
  Fits x n a.zero p ∧ Fits x n a.one q

def Models {A : Type} [Fintype A] (x z v : ℝ) (a : A → Data) (b : Branch) (n : ℕ) (p : ℝ) :=
  Pair x n b (p * count x z v a false) (p * count x z v a true)

theorem combine {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {a : A → Data} {b : B → Data} {c : C → Data} {u w y t : Branch}
    (h : Pair x m t s (s*z)) (ha : Models x z v a u n p)
    (hb : Models x z v b w i q) (hc : Models x z v c y j r) :
    Models x z v (graft a b c) (TSP.Block.join t u w y) (m+(n+i+j)) (s*(p*q*r)) := by
  have h0 := (h.1.mul' ((ha.1.mul' hb.1).mul' hc.1)).plus' (h.2.mul'
    (((ha.2.mul' hb.2).mul' hc.1).plus'
      (((ha.2.mul' hb.1).mul' hc.2).plus' ((ha.1.mul' hb.2).mul' hc.2))))
  have h1 := (h.1.mul' ((ha.2.mul' hb.2).mul' hc.2)).plus' (h.2.mul'
    (((ha.2.mul' hb.1).mul' hc.1).plus'
      (((ha.1.mul' hb.2).mul' hc.1).plus' ((ha.1.mul' hb.1).mul' hc.2))))
  refine ⟨⟨h0.1,h0.2.trans ?_⟩,⟨h1.1,h1.2.trans ?_⟩⟩ <;>
    simp only [recurrence,Bool.false_eq_true,↓reduceIte,sum0,sum1] <;> ring

theorem evaluate {u t : Branch} (h : Pair x m t s (s*z)) (a : Pair x n u p (p*v)) :
    value 1 x (tree u t) = s^10*p^3*W x z v := by
  have pin : Models x z v socket stub 1 1 := by
    simp [Models,Pair,Fits,stub,count,entry,cost,socket,value]
  have pp : Models x z v port u n p := by
    simpa [Models,count,Fintype.sum_bool,entry,cost,port] using a
  have l := combine h pin pin pin
  have o := combine h l l pp
  have b := combine h o pin pin
  have c := combine h b l pp
  have g := (b.1.mul' c.1).plus' (b.2.mul' c.2)
  refine g.2.trans ?_
  rw [dot]
  unfold middle side outer leaf
  ring

theorem shift (x : ℝ) (p : Poly) (n : ℕ) :
    value 1 x (List.replicate n 0 ++ p) = x^n * value 1 x p := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.cons_append,value,ih]; push_cast; ring
end Single
