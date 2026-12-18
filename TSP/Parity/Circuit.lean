module
public import TSP.Parity.Incidence
public import TSP.Parity.Mesh

@[expose] public section
noncomputable section
namespace Star
open Finset Journey
set_option maxHeartbeats 2200000
variable {k n m L l : ℕ}

def chainAt (w : Flow n m k L) : Bundle n m k → Chain L
  | .inl (x,v,b) => w.check x v b
  | .inr (.inl p) => w.arm p
  | .inr (.inr i) => w.stem i

def rr (T : Template k) (w : Flow n m k L) (e : Rails n k) := railMult T w e.1 e.2
def vector (T : Template k) (w : Flow n m k (l+1)) : Road n m k l → ℕ :=
  counts (rr T w) (fun b => (chainAt w b).mult)

theorem single_iff (T : Template k) (a : Label k) (e : Link k) :
    single T a e = 1 ↔ chosen T a e := by
  rcases e with ⟨b,i⟩|⟨b,i,j⟩|e <;> simp [single,chosen,atPort,mark]
  exact decide_eq_true_iff
theorem single_le (T : Template k) (a : Label k) (e : Link k) :
    single T a e ≤ 1 := by
  rcases e with ⟨b,i⟩|⟨b,i,j⟩|e <;> simp only [single] <;> exact Bool.toNat_le _
theorem rr_mod (T : Template k) (w : Flow n m k L) (e : Rails n k) :
    rr T w e % 2 = single T (w.bits e.1) e.2 := by
  have := single_le T (w.bits e.1) e.2
  unfold rr railMult;omega
theorem rr_pos (T : Template k) (w : Flow n m k L) (x : Fin n) (e : Link k) :
    0 < rr T w (x,e) ↔ chosen T (w.bits x) e ∨ 0 < w.extra x e := by
  rw [← single_iff];have := single_le T (w.bits x) e
  change 0 < single T (w.bits x) e + 2*w.extra x e ↔ _
  omega

def cardColor (z : Cut n m k) : Joint n m k → Bool
  | none => false
  | some (.inl (x,v,b)) => z.node x v b
  | some (.inr (.inl p)) => z.literal p
  | some (.inr (.inr i)) => z.center i

theorem joined_iff (T : Template k) (F : Formula m n k) (w : Flow n m k (l+1)) :
    Joined (frame T F l) (rr T w) (chainAt w) ↔ Spanning T F w := by
  constructor
  · intro h z u
    have t : ∀ j, cardColor z j = false := by
      have rail (e : Rails n k) (he : 0 < rr T w e) :
          cardColor z ((frame T F l).rail.a e) = cardColor z ((frame T F l).rail.b e) := by
        obtain ⟨x,e⟩ := e
        have ht := u.2.2.2 x e ((rr_pos T w x e).mp he)
        rcases e with q|⟨b,i,j⟩|e <;> exact ht
      have path (p : Bundle n m k) (hp : Whole (chainAt w p)) :
          cardColor z (pathStart p) = cardColor z (pathEnd p) := by
        rcases p with ⟨x,v,b⟩|p|i
        · exact u.1 x v b hp
        · exact u.2.1 p hp
        · exact u.2.2.1 i hp
      exact fun j => h _ rail path j none
    exact ⟨fun x v b => t (node x v b),fun p => t (literal p),fun i => t (center i)⟩
  intro h z hr hp
  let z' (j : Joint n m k) := decide (z j ≠ z none)
  let cut : Cut n m k := ⟨fun x v b => z' (node x v b),fun p => z' (literal p),
    fun i => z' (center i)⟩
  have step (a b : Joint n m k) (e : z a = z b) : z' a = z' b := by simp [z',e]
  have hn : NoCrossing T F w cut := by
    refine ⟨fun x v b t => step _ _ (hp (.inl (x,v,b)) t),
      fun p t => step _ _ (hp (.inr (.inl p)) t),?_,?_⟩
    · intro i t
      have e : z (center i) = z none := hp (.inr (.inr i)) t
      simp [cut,z',e]
    intro x e d
    have t := step _ _ (hr (x,e) ((rr_pos T w x e).mpr d))
    rcases e with q|⟨b,i,j⟩|e <;> exact t
  obtain ⟨v,u,s⟩ := h cut hn
  have t (j : Joint n m k) : z j = z none := by
    suffices z' j = false by simpa [z'] using this
    rcases j with _|⟨⟨x,a,b⟩⟩|⟨p⟩|⟨i⟩
    · simp [z']
    · exact v x a b
    · exact u p
    · exact s i
  exact fun i j => (t i).trans (t j).symm

theorem edge_spend (T : Template k) (F : Formula m n k) (w : Flow n m k (l+1)) :
    spend (graph T F l) (vector T w) = edgeCost T w := by
  rw [graph,vector,outlay,spend,Fintype.sum_prod_type,
      Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [edgeCost,frame,chainAt,pathWeight,lengthPaid,
    Fintype.sum_prod_type, sum_add_distrib, mul_one]
  simp only [mul_comm _ 2, mul_comm _ (2*(l+1)),rr]
  ring
end Star
