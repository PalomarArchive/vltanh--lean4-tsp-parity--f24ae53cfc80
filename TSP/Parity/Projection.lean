module
public import TSP.Parity.Network

@[expose] public section
noncomputable section
namespace Star
open Finset
set_option maxHeartbeats 2000000
variable {L k m n : ℕ}

def need (b : ℕ) := if b = 0 then 2 else 1

theorem repair (p : Chain L) : L * need p.bit ≤ lengthPaid p + 2 := by
  let err (i : Fin L) := if p.mult i = 0 then 1 else 0
  have hb (i : Fin L) : need p.bit ≤ p.mult i + 2*err i := by
    have := p.same i
    unfold need err
    split_ifs <;> omega
  have h := sum_le_sum (s := univ) fun i _ => hb i
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib,←mul_sum] at h
  have u : (∑ i, err i) ≤ 1 := by
    unfold err
    rw [sum_boole,Nat.cast_id]
    exact card_le_one.mpr fun i hi j hj => p.gap _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2
  unfold lengthPaid
  omega

theorem legal_of_even {T : Template k} {F : Formula m n k} {w : Flow n m k L}
    (h : EvenFlow T F w) (x : Fin n) : Legal T (w.bits x) := by
  refine ⟨h.1 x,fun v => ?_⟩
  have := h.2.1 x v true
  have := h.2.1 x v false
  omega

theorem check_lower {T : Template k} {F : Formula m n k} {w : Flow n m k L}
    (h : EvenFlow T F w) (x : Fin n) (v : V k) :
    L * price T (w.bits x) v ≤ checkerCost T w x v + 8 := by
  have u := h.2.1 x v true
  have a := (w.check x v true).small
  have b := (w.check x v false).small
  have r : 2 + loadAt T (w.bits x) v true % 2 ≤
      need (w.check x v true).bit + need (w.check x v false).bit := by
    unfold need;split_ifs <;> omega
  have t := Nat.mul_le_mul_left L r
  rw [mul_add L (need _) (need _)] at t
  have := repair (w.check x v true)
  have := repair (w.check x v false)
  simp only [price,localPrice,checkerCost,mul_add,mul_left_comm L 2] at *
  omega

theorem row_lower {T : Template k} {F : Formula m n k} {w : Flow n m k L}
    (h : EvenFlow T F w) (i : Fin m) :
    L * eqPrice (fun j => singles T F w.bits (i,j)) ≤ rowCost T F w i + 10 := by
  let t : Triple := fun j => singles T F w.bits (i,j)
  have arm (j : I) :
      L * (if t j then 1 else 2) ≤ lengthPaid (w.arm (i,j)) + 2 := by
    have e : (if t j then 1 else 2) = need (w.arm (i,j)).bit := by
      rw [h.2.2.1]
      change _ = need (t j).toNat
      cases t j <;> rfl
    rw [e]; exact repair _
  have st : (if count3 t % 2 = 1 then 1 else 2) = need (w.stem i).bit := by
    rw [h.2.2.2]
    simp only [h.2.2.1,Fin.sum_univ_three]
    change _ = need (count3 t % 2)
    unfold need; split_ifs <;> omega
  have arms := sum_le_sum (s := univ) fun j _ => arm j
  rw [←mul_sum, sum_add_distrib,sum_const,card_univ,smul_eq_mul] at arms
  have stem := repair (w.stem i)
  rw [← st] at stem
  change L * eqPrice t ≤ _
  rw [eqPrice,rowCost, mul_add, mul_add, mul_left_comm L 2]
  change _ ≤ _ + L * count3 t + 10
  have : Fintype.card I = 3 := Fintype.card_fin _
  omega

theorem project {T : Template k} {F : Formula m n k} {w : Flow n m k L}
    (h : EvenFlow T F w) (sp : Spanning T F w) :
    L * bill T F w.bits ≤ networkCost T F w + 106*m := by
  have var (x : Fin n) : L * variablePrice T (w.bits x) ≤
      ((∑ v, checkerCost T w x v) + 4*L * ∑ e, w.extra x e) + (8*k)*8 := by
    have hv := sum_le_sum (s := univ) fun v _ => check_lower h x v
    rw [←mul_sum,sum_add_distrib,sum_const,card_univ,vertex_count,smul_eq_mul] at hv
    have count : (doubles w x).card ≤ ∑ e, w.extra x e := by
      rw [doubles,← Nat.cast_id (filter _ _).card, ←sum_boole]
      apply sum_le_sum; intro e _; split <;> omega
    have hc := Nat.mul_le_mul_left (4*L) ((service_lower (spanning_served sp x)).trans count)
    rw [variablePrice,mul_add,←mul_assoc L 4,mul_comm L 4]
    omega
  have v := sum_le_sum (s := univ) fun x _ => var x
  have e := sum_le_sum (s := univ) fun i _ => row_lower h i
  rw [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at v e
  have sz := size F
  have id : n * (8*k*8) = 96*m := by nlinarith
  rw [id] at v
  rw [bill,networkCost,mul_add]
  omega

/-- **Network bound** (`lem:network`). Majority decoding charges changes to mixed checker pairs. -/
theorem lower {T : Template k} (g : Good T.π) (F : Formula m n k) (w : Flow n m k L)
    (h : EvenFlow T F w) (sp : Spanning T F w) :
    ∃ d : Fin n → Bool,
      L * (80*m + 2 * violations F d) ≤ networkCost T F w + 106*m :=
  ⟨fun x => majority (w.bits x),
    (Nat.mul_le_mul_left _ (sound g F w.bits (legal_of_even h))).trans (project h sp)⟩
end Star
