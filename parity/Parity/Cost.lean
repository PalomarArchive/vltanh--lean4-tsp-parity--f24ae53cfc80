module
public import Parity.Components

@[expose] public section
noncomputable section
namespace Star
open Finset
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1024
variable {k B n m : ℕ}

/-- Single-rail incidence counts at the positive and negative checkers. -/
def uses (s : Bool) (t : Triple) (p : Bool) (u : Triple) (b : Bool) : ℕ :=
  ((s == b) && (p == b)).toNat + count3 (fun j => (t j == b) && (u j == b))

def loadAt (T : Template k) (a : Label k) (v : V k) (b : Bool) :=
  uses (first T.signs v) (rest T.signs v) (first a v) (rest a v) b

def Legal (T : Template k) (a : Label k) :=
  Coherent T.π a ∧ ∀ v, loadAt T a v true % 2 = loadAt T a v false % 2

abbrev isolated (T : Template k) (a : Label k) (v : V k) :=
  loadAt T a v true + loadAt T a v false = 0

/-- Cost in half-units. Two compulsory checker edges with one extra
    traversal for odd degree, plus half of each incident single rail. -/
def localPrice (i j : ℕ) := 2*(2 + i%2) + i+j
def price (T : Template k) (a : Label k) (v : V k) :=
  localPrice (loadAt T a v true) (loadAt T a v false)
def variablePrice (T : Template k) (a : Label k) :=
  (∑ v, price T a v) + 4 * components T a

/-- A forced arm is traversed once at a true literal and twice otherwise.
    The unit stem to a common hub is traversed once for odd parity and
    twice for even parity. The final summand is the literal rail charge. -/
def eqPrice (t : Triple) :=
  (∑ i, (if t i then 1 else 2 : ℕ)) + 2 * (if count3 t % 2 = 1 then 1 else 2) + count3 t

def bill (T : Template k) (F : Formula m n k) (a : Fin n → Label k) :=
  (∑ x, variablePrice T (a x)) + ∑ i, eqPrice (fun j => singles T F a (i,j))

theorem eqPrice_eq : ∀ t : Triple, eqPrice t = 8 + 2 * bad t := by decide +kernel

theorem isolated_iff (T : Template k) (a : Label k) (v : V k) :
    isolated T a v ↔ first T.signs v ≠ first a v ∧ ∀ j, rest T.signs v j ≠ rest a v j := by
  have h : ∀ (s : Bool) (t : Triple) (p : Bool) (u : Triple),
      uses s t p u true + uses s t p u false = 0 ↔ s ≠ p ∧ ∀ j, t j ≠ u j := by decide +kernel
  exact h _ _ _ _

theorem single_closed {T : Template k} {a : Label k} (co : Coherent T.π a)
    (v : V k) (iso : isolated T a v) : Closed T a {v} := by
  obtain ⟨d,e⟩ := (isolated_iff _ _ _).mp iso
  refine ⟨singleton_nonempty _,?_,?_,?_⟩
  · intro b i eq mem
    obtain rfl := mem_singleton.mp mem
    exact d eq
  · intro b i j eq
    constructor
    · intro mem; obtain rfl := mem_singleton.mp mem; exact False.elim (e j eq)
    · intro mem; obtain rfl := mem_singleton.mp mem; exact False.elim (d eq)
  · intro u eq
    have m : readBit (T.signs true).stub u = readBit (a true).stub u := of_decide_eq_true eq
    constructor
    · intro mem; obtain rfl := mem_singleton.mp mem; exact False.elim (e u.2.2 m)
    · intro mem; obtain rfl := mem_singleton.mp mem
      rw [T.common u,co u] at m
      exact False.elim (e (T.π u).2.2 m)

open scoped Classical in
theorem credit {T : Template k} {a : Label k} (co : Coherent T.π a) :
    (∑ v, if isolated T a v then 1 else 0 : ℕ) ≤ components T a := by
  classical
  let S := univ.filter (isolated T a)
  let f : V k → Region k := fun v => {v}
  have hp : S.image f ∈ packs T a := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_⟩
    · intro R hr
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
      exact single_closed co _ (mem_filter.mp hv).2
    · intro R hr U hu ne
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
      change Disjoint ({v} : Region k) {w}
      simpa [f] using (show v ≠ w from fun h => ne (congrArg f h))
  have t := le_sup (f := Finset.card) hp
  rw [card_image_of_injective S (show Function.Injective f from fun _ _ h =>
    singleton_inj.mp h)] at t
  rw [sum_boole, Nat.cast_id]
  exact t

theorem balance_at (T : Template k) (v : V k) :
    (first T.signs v).toNat + count3 (rest T.signs v) = 2 := by
  rcases v with ⟨b,i,_|j⟩
  · exact (T.balanced b).1 i
  · exact (T.balanced b).2.1 i j

theorem mixed_at (a : Label k) :
    (∑ v, mixed (first a v) (rest a v)) = Mixed a := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  have side (b : Bool) :
      ∑ v : Fin k × Option I, mixed (first a (b,v)) (rest a (b,v)) = M (a b) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl; intro i _
    rw [Fintype.sum_option]
    rfl
  rw [side,side];rfl

theorem vertex_count (k : ℕ) : Fintype.card (V k) = 8*k := by
  simp [V,I];omega

theorem price_bound {T : Template k} {a : Label k} (ok : Legal T a) :
    48*k + 2 * Mixed a ≤ variablePrice T a := by
  classical
  have h : ∀ (s : Bool) (t : Triple) (p : Bool) (u : Triple),
      s.toNat + count3 t = 2 →
      uses s t p u true % 2 = uses s t p u false % 2 →
      6 + 2*mixed p u ≤ localPrice (uses s t p u true) (uses s t p u false) +
        4 * (if uses s t p u true + uses s t p u false = 0 then 1 else 0) := by decide +kernel
  have v (z : V k) : 6 + 2*mixed (first a z) (rest a z) ≤ price T a z +
      4 * (if isolated T a z then 1 else 0) := by
    unfold isolated
    exact h _ _ _ _ (balance_at T z) (ok.2 z)
  have t := sum_le_sum (s := univ) (fun z _ => v z)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,vertex_count,smul_eq_mul,
      ← mul_sum, ← mul_sum, mixed_at] at t
  have := credit ok.1
  unfold variablePrice
  omega

theorem pure (T : Template k) (d : Bool) : Legal T (paintAll d) ∧
    variablePrice T (paintAll d) = 48*k + 4 * components T (paintAll d) := by
  have h : ∀ (s : Bool) (t : Triple) (u : Bool), s.toNat + count3 t = 2 →
      uses s t u (fun _ => u) true % 2 = uses s t u (fun _ => u) false % 2 ∧
      localPrice (uses s t u (fun _ => u) true) (uses s t u (fun _ => u) false) = 6 :=
    by decide +kernel
  have v (z : V k) : loadAt T (paintAll d) z true % 2 = loadAt T (paintAll d) z false % 2 ∧
      price T (paintAll d) z = 6 := by
    rcases z with ⟨b,i,_|j⟩
    · exact h _ _ d (balance_at T (b,i,none))
    · exact h _ _ d (balance_at T (b,i,some j))
  refine ⟨⟨fun _ => rfl, fun z => (v z).1⟩,?_⟩
  rw [variablePrice,sum_congr rfl (fun z _ => (v z).2),sum_const,card_univ,
      vertex_count,smul_eq_mul]
  omega

theorem equation_total (T : Template k) (F : Formula m n k) (a : Fin n → Label k) :
    (∑ i, eqPrice (fun j => singles T F a (i,j))) = 8*m + 2 * score (singles T F a) := by
  simp only [eqPrice_eq,sum_add_distrib,← mul_sum,score,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]
  rw [Nat.mul_comm m]

theorem sound {T : Template k} (h : Good T.π) (F : Formula m n k) (a : Fin n → Label k)
    (ok : ∀ x, Legal T (a x)) :
    80*m + 2 * violations F (fun x => majority (a x)) ≤ bill T F a := by
  have t := sum_le_sum (s := univ) fun x _ => price_bound (ok x)
  rw [sum_add_distrib, sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum,
    Nat.mul_comm n, mul_assoc] at t
  have := decode h F a fun x => (ok x).1
  have u := size F
  rw [mul_assoc 2 k n] at u
  rw [bill,equation_total]
  omega

theorem complete {T : Template k} (h : Thin T.π B) (F : Formula m n k) (d : Fin n → Bool) :
    ∃ a : Fin n → Label k, (∀ x, Legal T (a x)) ∧
      B * bill T F a ≤ B * (80*m + 2*violations F d) + 6*m := by
  let a (x : Fin n) : Label k := paintAll (d x)
  refine ⟨a,fun x => (pure T (d x)).1,?_⟩
  have eq : singles T F a = lit F d := by rfl
  have hv (x : Fin n) : variablePrice T (a x) = 48*k + 4*components T (a x) := (pure T (d x)).2
  have w := sum_le_sum (s := univ) fun x _ => packing_bound h (d x)
  rw [←mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm n] at w
  have u := size F
  rw [mul_assoc 2 k n] at u
  rw [bill,equation_total,eq,sum_congr rfl (fun x _ => hv x),
      sum_add_distrib, sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum,
      Nat.mul_comm n,mul_assoc]
  unfold violations a
  nlinarith [congrArg (fun x => B*x) u]

end Star
