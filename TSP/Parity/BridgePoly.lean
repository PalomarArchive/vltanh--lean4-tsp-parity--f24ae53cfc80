module
public import TSP.Parity.Envelope
public import TSP.Parity.BarrierWeights

@[expose] public section
noncomputable section
namespace TSP.Mix
open TSP.Hom TSP.Block
set_option maxHeartbeats 1200000

namespace Bridge
variable {r : Row} {u v x : ℝ}

theorem transformed (p : Poly) (hd : (r.den : ℝ)*(u+v) = 1) :
    value u v (tr r p) = value 1 (point r u v) p := by
  have h : (r.den:ℝ)*u+r.den*v=1 := by rw [← mul_add,hd]
  have l (n : ℕ) : value u v (lp r.den r.den n) = 1 := by
    induction n with
    | zero => simp [value,lp]
    | succ n ih => rw [lp,value_line,h,ih,one_mul]
  simp only [point,h,div_one,tr]
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [change,value_plus _ _ _ _ (by simp),value_scale,l,value_line,ih,value,one_pow]

theorem at_mono (n k c : ℕ) : value 1 x (mono n k c) = c*x^k := by
  have zero (i : ℕ) : value 1 x (List.replicate i 0) = 0 := by
    simpa [value] using value_pad 1 x [] i
  have aux (t : Poly) (i : ℕ) :
      value 1 x (List.replicate i 0 ++ t) = x^i * value 1 x t := by
    induction i with
    | zero => simp
    | succ i ih => rw [List.replicate_succ,List.cons_append,value,ih]; push_cast; ring
  rw [mono,aux,value,zero,one_pow]
  ring

theorem at_binomial (n : ℕ) : value 1 x (binomial n) = (1+x^2)^n := by
  induction n with
  | zero => simp [binomial,value]
  | succ n ih =>
    change value 1 x (mul (binomial n) [1,0,1]) = _
    rw [value_mul,ih,pow_succ]
    simp [value]
    ring

theorem at_pow (a : Poly) (n : ℕ) : value u v (powP a n) = value u v a ^ n := by
  induction n with
  | zero => simp [powP,value]
  | succ n ih =>
    change value u v (mul a (powP a n)) = _
    rw [value_mul,ih,pow_succ,mul_comm]

theorem len_mono {n k : ℕ} (c : ℕ) (he : k ≤ n) : (mono n k c).length = n+1 := by
  simp [mono]
  omega

theorem len_mul {p q : Poly} {a b : ℕ} (hp : p.length = a+1) (hq : q.length = b+1) :
    (mul p q).length = a+b+1 := by
  cases q with
  | nil => simp at hq
  | cons y q =>
    change (times y q p).length = _
    rw [len_times,hp]
    simp at hq
    omega

theorem len_pow {p : Poly} {a : ℕ} (hp : p.length = a+1) (n : ℕ) :
    (powP p n).length = a*n+1 := by
  induction n with
  | zero => simp [powP]
  | succ n ih =>
    change (mul p (powP p n)).length = _
    rw [len_mul hp ih,Nat.mul_succ,Nat.add_comm a]

theorem zip (hu : 0 ≤ u) (hv : 0 ≤ v) (p q : Poly) (e : p.length = q.length) :
    max (value u v p) (value u v q) ≤ value u v (List.zipWith Nat.max p q) := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [value]
  | cons a p ih =>
    cases q with
    | nil => simp at e
    | cons b q =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      have t := max_le_iff.mp (ih q e)
      simp only [List.zipWith_cons_cons,value,List.length_zipWith,e,min_self]
      apply max_le
      · exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_max_left a b)
          (by positivity)) (mul_le_mul_of_nonneg_left t.1 hv)
      · exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_max_right a b)
          (by positivity)) (mul_le_mul_of_nonneg_left t.2 hv)

end Bridge
end TSP.Mix
