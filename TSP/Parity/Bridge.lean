module
public import TSP.Parity.BridgeTerms

@[expose] public section
noncomputable section
namespace TSP.Mix
open TSP.Hom TSP.Block
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace Bridge
variable {h : ℕ} {r : Row} {u v : ℝ} {a : Profile}

theorem best (g : FitsRow h r) (hd : (r.den:ℝ)*(u+v)=1)
    (hu : 0 ≤ u) (hv : 0 < v) (hx : 0 < point r u v)
    (l : List MD) (ok : ∀ d ∈ l, Fits h r a d) :
    (bestP h r a l).length = room h r a+1 ∧
    cost h r a (point r u v) * Barrier.maximum (split r (point r u v)) (port r (point r u v)) l ≤
      value u v (bestP h r a l) := by
  induction l with
  | nil =>
    simp only [bestP,List.foldr_nil,List.length_replicate,Barrier.maximum,mul_zero,true_and]
    exact value_nn hu hv.le _
  | cons d l ih =>
    rw [List.forall_mem_cons] at ok
    obtain ⟨e,t⟩ := ih ok.2
    have f : (opt h r a d).length = room h r a+1 := by
      rw [opt,tr,len_change,len_mono _ ok.1.1]
    change (List.zipWith Nat.max (opt h r a d) (bestP h r a l)).length = _ ∧
      cost h r a (point r u v) * max _ _ ≤ _
    refine ⟨by rw [List.length_zipWith,f,e,min_self],?_⟩
    rw [mul_max_of_nonneg _ _ (by unfold cost; positivity)]
    apply le_trans _ (zip hu hv.le (opt h r a d) (bestP h r a l) (f.trans e.symm))
    exact max_le_max (le_of_eq (at_opt g hd hx ok.1).symm) t

theorem upper_bound (g : FitsRow h r) (hd : (r.den:ℝ)*(u+v)=1)
    (hu : 0 ≤ u) (hv : 0 < v) (hx : 0 < point r u v) (ok : FitsProfile h r a) :
    let x := point r u v
    let z := split r x
    (upper h r a).length = 10*h+1 ∧
    charge h r x * (a.2.1 * (1+3*x^2*z)^(2*h-a.1) * (x^3+3*x*z)^a.1 *
      Barrier.maximum z (port r x) a.2.2) ≤ value u v (upper h r a) := by
  obtain ⟨e,f⟩ := best g hd hu hv hx a.2.2 ok.2.2
  have E : (evenP r).length = n₀ r + 1 := by
    rw [evenP,tr,len_change,len_plus _ _ (by rw [len_mono _ (Nat.zero_le _),
      len_mono _ (le_refl _)]),len_mono _ (Nat.zero_le _)]
  have O : (oddP r).length = n₁ r + 1 := by
    have k : oddSplit r ≤ n₁ r := g.2.2.2.2.2.2.2.1
    rw [oddP,tr,len_change,len_plus _ _ (by rw [len_mono _ k,
      len_mono _ (le_refl _)]),len_mono _ (le_refl _)]
  let x := point r u v
  let z := split r x
  let M := Barrier.maximum z (port r x) a.2.2
  have eq : upper h r a = scale a.2.1
      (mul (mul (powP (evenP r) (2*h-a.1)) (powP (oddP r) a.1)) (bestP h r a a.2.2)) := rfl
  rw [eq]
  refine ⟨?_,?_⟩
  · rw [len_scale,len_mul (len_mul (len_pow E _) (len_pow O _)) e,ok.2.1]
  rw [value_scale,value_mul,value_mul,at_pow,at_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left f (mul_nonneg (pow_nonneg (value_nn hu hv.le _) _)
      (pow_nonneg (value_nn hu hv.le _) _))) (Nat.cast_nonneg _))
  have ca : (r.c*r.a:ℝ)^(2*h-a.1)*(r.c*r.a:ℝ)^a.1 = (r.c*r.a:ℝ)^(2*h) := by
    rw [← pow_add,ok.1]
  apply le_of_eq
  calc
    _ = a.2.1 * (((r.c*r.a:ℝ)*(1+3*x^2*z))^(2*h-a.1) *
        ((r.c*r.a:ℝ)*(x^3+3*x*z))^a.1 * (((r.c*r.a:ℝ)^(nodes h)*x^(shift h r))*M)) := by
      rw [mul_pow (r.c*r.a:ℝ) (1+3*x^2*z),mul_pow (r.c*r.a:ℝ) (x^3+3*x*z)]
      unfold charge
      rw [pow_add,← ca]
      dsimp only [M,x,z]
      ring
    _ = _ := by
      rw [← at_even g hd hx,← at_odd g hd hx,cost,pow_add,pow_mul,mul_pow _ (point r u v ^ remove r)]
      dsimp only [M,x,z]
      ring

def total (h : ℕ) (r : Row) (l : List Profile) :=
  l.foldr (fun f p => plus (upper h r f) p) (List.replicate (10*h+1) 0)

theorem total_bound (g : FitsRow h r) (hd : (r.den:ℝ)*(u+v)=1)
    (hu : 0 ≤ u) (hv : 0 < v) (hx : 0 < point r u v)
    (l : List Profile) (ok : ∀ a ∈ l, FitsProfile h r a) :
    let x := point r u v
    (total h r l).length = 10*h+1 ∧
    charge h r x * Barrier.count h x (split r x) (port r x) l ≤ value u v (total h r l) := by
  induction l with
  | nil =>
    simp only [total,List.foldr_nil,List.length_replicate,Barrier.count,mul_zero,true_and]
    exact value_nn hu hv.le _
  | cons a l ih =>
    rw [List.forall_mem_cons] at ok
    obtain ⟨e,t⟩ := ih ok.2
    obtain ⟨p,q⟩ := upper_bound g hd hu hv hx ok.1
    have eq : total h r (a::l) = plus (upper h r a) (total h r l) := rfl
    rw [eq,len_plus _ _ (p.trans e.symm),value_plus _ _ _ _ (p.trans e.symm)]
    refine ⟨p,?_⟩
    rw [Barrier.count,List.foldr_cons,mul_add]
    exact add_le_add q t

end Bridge

open Bridge

/-- The coefficientwise maximum dominates the normalized profile sum. -/
theorem bridge {r : Row} {h : ℕ} {U V : ℝ}
    (hr : r = first ∨ r = middle ∨ r = penultimate ∨ r = endpoint)
    (hh : h = 4 ∨ h = 6) (hu : 0 ≤ U) (hv : 0 < V)
    (hd : (r.den:ℝ)*(U+V)=1) (hb : 0 < value U V (base h r)) :
    let x := point r U V
    let v := (r.a:ℝ)/x^r.k
    let b := (r.num:ℝ)/(r.c*x^r.i)
    Barrier.R x h (b/v) v ≤ ratio h r U V := by
  obtain ⟨g,ok⟩ := degrees hr hh
  have ha := g.1
  have hc := g.2.1
  have hn := g.2.2.1
  have hi := g.2.2.2.1
  have hx : 0 < point r U V := by
    rw [point,← mul_add,hd,div_one]
    positivity
  have e : enumerate h = Barrier.profiles h := by
    rcases hh with rfl|rfl
    · exact allFour
    · exact allSix
  change Barrier.R (point r U V) h (Bridge.split r (point r U V)) (port r (point r U V)) ≤ _
  rw [Barrier.R,e,ratio]
  have t := (total_bound g hd hu hv hx _ ok).2
  have k : 0 < charge h r (point r U V) := by unfold charge; positivity
  rw [← mul_div_mul_left _ _ k.ne',← at_base g hd hx]
  exact div_le_div_of_nonneg_right t hb.le

end TSP.Mix
