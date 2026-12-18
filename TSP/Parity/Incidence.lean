module
public import TSP.Parity.Source

@[expose] public section
noncomputable section
namespace Star
open Finset
set_option maxHeartbeats 2000000
variable {k m n L : ℕ}

def single (T : Template k) (a : Label k) : Link k → ℕ
  | .inl q => (mark (atPort T.signs q) (atPort a q)).toNat
  | .inr (.inl (b,i,j)) => (mark ((T.signs b).spoke i j) ((a b).spoke i j)).toNat
  | .inr (.inr e) => (rail T a true e).toNat

def loadSum (T : Template k) (a : Label k) (v : V k) :=
  loadAt T a v true + loadAt T a v false

theorem count_vertex (T : Template k) (a : Label k) (v : V k) :
    loadSum T a v = (mark (first T.signs v) (first a v)).toNat +
      ∑ j, (mark (rest T.signs v j) (rest a v j)).toNat := by
  have h : ∀ (s : Bool) (t : Triple) (p : Bool) (u : Triple),
    uses s t p u true + uses s t p u false =
      (mark s p).toNat + ∑ j, (mark (t j) (u j)).toNat := by decide +kernel
  exact h _ _ _ _

theorem incidence {T : Template k} {a : Label k} (co : Coherent T.π a) :
    (∑ v, loadSum T a v) + (∑ q, single T a (.inl q)) = 2 * ∑ e, single T a e := by
  have one (b : Bool) (i : Fin k) :
      (∑ j : Option I, loadSum T a (b,i,j)) =
        single T a (.inl (b,i)) + 2*(∑ j, single T a (.inr (.inl (b,i,j)))) +
          ∑ j, ∑ z, (rail T a b (i,j,z)).toNat := by
    rw [Fintype.sum_option]
    simp only [count_vertex, sum_add_distrib, first, rest, single, atPort, rail, readBit]
    ring
  have bank (b : Bool) :
      (∑ v : Fin k × Option I, loadSum T a (b,v)) =
        (∑ i, single T a (.inl (b,i))) +
        2 * (∑ p : Fin k × I, single T a (.inr (.inl (b,p)))) +
        ∑ e, (rail T a b e).toNat := by
    rw [Fintype.sum_prod_type, sum_congr rfl (fun i _ => one b i)]
    simp only [sum_add_distrib,←mul_sum,Fintype.sum_prod_type]
  have rr : (∑ e, (rail T a false e).toNat) = ∑ e, (rail T a true e).toNat := by
    symm
    exact Fintype.sum_equiv T.π _ _ fun e => by rw [rail,rail,T.common e,co e]
  rw [Fintype.sum_prod_type,Fintype.sum_bool,bank true,bank false,rr,
    Fintype.sum_sum_type,Fintype.sum_sum_type]
  have pp : (∑ q, single T a (.inl q)) = (∑ i, single T a (.inl (true,i))) +
      ∑ i, single T a (.inl (false,i)) := by rw [Fintype.sum_prod_type,Fintype.sum_bool]
  have ss : (∑ p, single T a (.inr (.inl p))) =
      (∑ p, single T a (.inr (.inl (true,p)))) +
      ∑ p, single T a (.inr (.inl (false,p))) := by rw [Fintype.sum_prod_type,Fintype.sum_bool]
  rw [pp,ss]
  have st (e : Stub k) : single T a (.inr (.inr e)) = (rail T a true e).toNat := rfl
  simp only [st]
  ring

theorem ports (T : Template k) (F : Formula m n k) (a : Fin n → Label k) :
    (∑ i, count3 (fun j => singles T F a (i,j))) =
      ∑ x, ∑ q, single T (a x) (.inl q) := by
  let g (p : Fin n × Port k) := single T (a p.1) (.inl (T.slots p.2))
  have each (p : Fin m × I) : (singles T F a p).toNat = g (F p) := by
    simp only [g,singles,single,mark]
    rw [T.polarity]
    simp [eq_comm]
  have e (i : Fin m) : count3 (fun j => singles T F a (i,j)) =
      ∑ j, (singles T F a (i,j)).toNat := by rw [Fin.sum_univ_three];rfl
  rw [sum_congr rfl (fun i _ => e i),←Fintype.sum_prod_type' _]
  simp only [each]
  rw [Equiv.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl;intro i _
  exact Equiv.sum_comp T.slots (fun q => single T (a i) (.inl q))

theorem hub {T : Template k} {F : Formula m n k} {w : Flow n m k L} (h : EvenFlow T F w) :
    (∑ i, (w.stem i).bit) % 2 = 0 := by
  have u (i : Fin m) : (w.stem i).bit = count3 (fun j => singles T F w.bits (i,j)) % 2 := by
    rw [h.2.2.2]
    simp only [h.2.2.1,Fin.sum_univ_three,count3]
  simp only [u]
  rw [←sum_nat_mod,ports,sum_nat_mod]
  have p (x : Fin n) : (∑ q, single T (w.bits x) (.inl q)) % 2 = 0 := by
    have l (v : V k) : loadSum T (w.bits x) v % 2 = 0 := by
      have := (legal_of_even h x).2 v
      unfold loadSum; omega
    have z : (∑ v, loadSum T (w.bits x) v) % 2 = 0 := by rw [sum_nat_mod];simp [l]
    have := incidence (h.1 x)
    omega
  simp [p]

def railMult (T : Template k) (w : Flow n m k L) (x : Fin n) (e : Link k) :=
  single T (w.bits x) e + 2 * w.extra x e

def edgeCost (T : Template k) (w : Flow n m k L) :=
  (∑ x, ((∑ e, (2*L) * railMult T w x e) +
    ∑ v, ∑ b, 2 * lengthPaid (w.check x v b))) +
    ∑ i, ((∑ j, lengthPaid (w.arm (i,j))) + 2 * lengthPaid (w.stem i))

theorem cost_identity {T : Template k} {F : Formula m n k} {w : Flow n m k L}
    (h : EvenFlow T F w) : networkCost T F w = edgeCost T w := by
  have term (x : Fin n) : ((∑ v, checkerCost T w x v) + 4*L * ∑ e, w.extra x e) +
      L * (∑ q, single T (w.bits x) (.inl q)) =
      (∑ e, (2*L) * railMult T w x e) + ∑ v, ∑ b, 2 * lengthPaid (w.check x v b) := by
    simp only [checkerCost, Fintype.sum_bool,railMult,sum_add_distrib,←mul_sum]
    have u := congrArg (fun z => L*z) (incidence (h.1 x))
    simp only [loadSum,sum_add_distrib] at u
    nlinarith
  have all := sum_congr (s₁ := univ) rfl (fun x _ => term x)
  rw [sum_add_distrib, ← mul_sum] at all
  unfold networkCost edgeCost
  rw [← all]
  simp only [rowCost,sum_add_distrib,←mul_sum,ports]
  ring
end Star
