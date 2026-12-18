module
public import TSP.Parity.Balance

@[expose] public section
noncomputable section
namespace Star
open Journey Finset
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3000000
variable {k m n l : ℕ}

def incidenceDegree (T : Template k) (F : Formula m n k) (w : Flow n m k (l+1)) :
    Joint n m k → ℕ
  | none => ∑ i, (w.stem i).bit
  | some (.inl (x,v,b)) => (w.check x v true).bit + (w.check x v false).bit +
      loadAt T (w.bits x) v b
  | some (.inr (.inl p)) => (w.arm p).bit + (singles T F w.bits p).toNat
  | some (.inr (.inr i)) => (w.stem i).bit + ∑ j, (w.arm (i,j)).bit

theorem balance_total (T : Template k) (F : Formula m n k) (w : Flow n m k (l+1))
    (co : ∀ x, Coherent T.π (w.bits x)) (z : Joint n m k → ℕ) :
    ends (frame T F l).rail (fun e => rr T w e % 2) z +
      ends (frame T F l).path (fun b => (chainAt w b).bit) z =
    ∑ j, incidenceDegree T F w j * z j := by
  rw [rail_tally T F w co,ends,Fintype.sum_option]
  simp only [frame,pathStart,pathEnd,chainAt,incidenceDegree,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_bool, mul_add,add_mul,sum_mul,sum_add_distrib,
    node,center,literal]
  ring

theorem even_iff (T : Template k) (F : Formula m n k) (w : Flow n m k (l+1))
    (co : ∀ x, Coherent T.π (w.bits x)) :
    EvenBase (frame T F l) (rr T w) (chainAt w) ↔ EvenFlow T F w := by
  unfold EvenBase
  simp_rw [balance_total T F w co]
  constructor
  · intro h
    have atj (j : Joint n m k) : incidenceDegree T F w j % 2 = 0 := by
      have t := h (fun u => if u = j then 1 else 0)
      simpa [mul_ite] using t
    refine ⟨co,fun x v b => atj (node x v b),fun p => ?_,fun i => ?_⟩
    · have t := atj (literal p)
      simp only [literal,incidenceDegree] at t
      have := (w.arm p).small
      have := Bool.toNat_le (singles T F w.bits p)
      omega
    have t := atj (center i)
    simp only [center,incidenceDegree] at t
    have := (w.stem i).small
    omega
  intro h z
  have atj (j : Joint n m k) : incidenceDegree T F w j % 2 = 0 := by
    rcases j with _|⟨⟨x,v,b⟩⟩|⟨p⟩|⟨i⟩
    · exact hub h
    · exact h.2.1 x v b
    · simp only [incidenceDegree,h.2.2.1];omega
    simp only [incidenceDegree,h.2.2.2];omega
  exact Nat.mod_eq_zero_of_dvd (dvd_sum fun j _ =>
    dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (atj j)) _)

theorem euler_iff (T : Template k) (F : Formula m n k) (w : Flow n m k (l+1))
    (co : ∀ x, Coherent T.π (w.bits x)) :
    Euler (graph T F l) (vector T w) ↔ EvenFlow T F w ∧ Spanning T F w := by
  rw [graph,vector,mesh_iff (p:=chainAt w),even_iff T F w co,joined_iff]
end Star
