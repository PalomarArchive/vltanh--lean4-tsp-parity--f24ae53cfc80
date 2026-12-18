module
public import TSP.Parity.SinglePoly

@[expose] public section
noncomputable section
namespace Single
open TSP.Hom TSP.Block TSP.Mix TSP.Cert
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {x : ℝ}

def Bound (x z v : ℝ) :=
  W x z v ^ 2 ≤ (z*v)^3 * ((1-x^2/100000)^2 * (1+x^2)^19)

private theorem bound {p r : Poly} {z v s : ℝ} (hs : 0 < s) (hz : 0 < z) (hv : 0 < v)
    (hp : value 1 x p = s * W x z v)
    (hr : value 1 x r = s^2 * (z*v)^3 * (1+x^2)^19) (h : realMargin p r 1 x) :
    Bound x z v := by
  have m := h.1
  rw [hp, hr,one_pow,mul_one,mul_one] at m
  have u : (1-x^2/32) ≤ (1-x^2/100000)^2 := by nlinarith [sq_nonneg (x^2)]
  apply le_of_mul_le_mul_left _ (show 0 < s^2 by positivity)
  apply le_trans (b:=(s^2 * (z*v)^3 * (1+x^2)^19)*(1-x^2/32))
  · linarith only [m]
  exact (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ s^2 * (z*v)^3 * (1+x^2)^19)).trans_eq
    (by ring)

private theorem low (hx : 0 < x) (h : x ≤ 1/2) :
    Bound x (x^2/10) (10/x^2) := by
  have a := (realIntervals (1/2-x) x (by linarith) hx).1
  rw [show (2:ℝ)*(1/2-x)+2*x=1 by ring] at a
  have b : value 1 x lowTree = 10^10 * (x^2)^3 * W x (x^2/10) (10/x^2) := by
    apply evaluate (m:=2) (n:=2)
    · norm_num [Pair,Fits,value]; ring
    · norm_num [Pair,Fits,value]; field_simp; trivial
  rw [lowTreeExpansion,value_pad,shift,one_pow,mul_one] at b
  apply bound (s:=10^10) (by positivity) (by positivity) (by positivity) _ _ a
  · apply mul_left_cancel₀ (show x^6 ≠ 0 by positivity)
    rw [b]; ring
  rw [rhsTrees.1,value_pad,value_scale,Bridge.at_binomial]
  push_cast
  field_simp
  ring

private theorem high (h : 1/2 < x) (hx : x ≤ 1) :
    Bound x (1/17) (1/x^4) := by
  have xp : 0 < x := by linarith
  have a := (realIntervals (1-x) (x-1/2) (by linarith) (by linarith)).2.1
  rw [show (2:ℝ)*(1-x)+2*(x-1/2)=1 by ring, show 1-x+2*(x-1/2)=x by ring] at a
  have b : value 1 x highTree = 17^10 * (x^4)^3 * W x (1/17) (1/x^4) := by
    apply evaluate (m:=0) (n:=4)
    · norm_num [Pair,Fits,value]
    · norm_num [Pair,Fits,value]; field_simp; trivial
  rw [highTreeExpansion,show [0] = List.replicate 1 (0:ℕ) from rfl,value_pad,shift,
    one_pow,mul_one,pow_one] at b
  apply bound (s:=17^10*x^11) (by positivity) (by positivity) (by positivity) _ _ a
  · apply mul_left_cancel₀ xp.ne'
    rw [b]; ring
  rw [rhsTrees.2,value_pad,shift,value_scale,Bridge.at_binomial]
  push_cast
  field_simp
  ring

theorem partition (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ z v : ℝ, 0 < z ∧ 1 ≤ v ∧ z*v ≤ 1 ∧ z ≤ x^2 ∧ Bound x z v := by
  rcases le_or_gt x (1/2) with h|h
  · refine ⟨_,_,by positivity,?_,?_,?_,low hx h⟩
    · rw [le_div_iff₀ (by positivity)]; nlinarith
    · field_simp; exact le_rfl
    nlinarith
  refine ⟨_,_,by norm_num,?_,?_,?_,high h hx1⟩
  · rw [le_div_iff₀ (by positivity),one_mul]; exact pow_le_one₀ hx.le hx1
  · have : (1/2:ℝ)^4 ≤ x^4 := pow_le_pow_left₀ (by norm_num) h.le _
    field_simp; linarith
  nlinarith
end Single
