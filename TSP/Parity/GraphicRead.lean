module
public import TSP.Parity.Strip

@[expose] public section
noncomputable section
namespace Fixture.Wiring
open Finset UnitNet Journey
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2400
variable {V E P L : Type} {n m k c r e u : ℕ} {G : Board.Shape V E P}
  {T : Board.Signed G k} {F : Star.Formula m n k} {w : Wiring T F L}
  {C : Check c e} {R : Row r u}
  {f : Road n m e u 3 V E P L → ℕ} {p : City n m c r 4 V L → ℕ}

def trim (f : Road n m e u 3 V E P L → ℕ) : Road n m e u 3 V E P L → ℕ
  | .inl i => f (.inl i) % 2
  | .inr j => f (.inr j)

theorem stem_exit [DecidableEq L] [Fintype V] [Fintype L] [Fintype E] [Fintype P]
    (i : Fin m) (l : L) (eu : Euler (w.graph C R street) f) :
    street.Exit (fun j => f (stemLink l j)) (w.sp f l) := by
  intro z stable ports j
  let q : City n m c r 4 V L → Bool
    | .inr (.inr (v,y)) => if v = l then z y else false
    | _ => false
  have a : Stable (w.graph C R street) f q := by
    rintro (⟨x,y|p⟩|v|a|b|⟨t,d⟩) used
    · rfl
    · rfl
    · obtain ⟨⟨t,b⟩,rfl⟩ := w.dup.surjective v
      simp only [q,graph,link,row,stem,Equiv.symm_apply_apply]
      split
      · subst t; exact (ports b used).symm
      rfl
    · rfl
    · rfl
    simp only [q,graph,link,stem]
    split
    · subst t;exact stable _ used
    rfl
  simpa [q,stem,row] using eu.2 q a (stem l j) (row i (R.port none))

variable [Fintype V] [Fintype L] [Fintype E] [Fintype P] [DecidableEq V] [DecidableEq L]
  {l : L}
theorem account (x : Fin n) (v : V) (eu : Euler (w.graph C R street) f)
    (ev : ∀ i, Even (deg (w.graph C R street) (trim f) i))
    (paid : Paid (w.graph C R street) (trim f) (stem l 0) p) :
    Account C (fun i => f (checkLink x v i)) (w.cp (trim f) x v) (fun i => p (check x v i)) := by
  refine ⟨fun i => ?_,fun i h => ?_,?_,?_⟩
  · have a := ev (check x v i)
    rw [w.degree] at a
    exact a
  · apply isolated paid _ (by simp [check,stem])
    rw [w.degree]
    exact h
  · intro z a b j
    have st := confined (w:=w) (C:=C) (R:=R) (S:=street) (d:=0) (f:=f)
      x v z a (fun i _ => b i (Nat.zero_lt_succ 0)) (fun _ => rfl)
    simpa [color,check,stem] using eu.2 _ st.1 (check x v j) (stem l 0)
  intro zero z a b j
  have st := confined (w:=w) (C:=C) (R:=R) (S:=street) (d:=p) (f:=trim f) x v z a b zero
  simpa [color,check] using paid _ st.1 rfl st.2 (check x v j)

theorem read_even (tally : Board.Tally G) (x : Fin n)
    (ev : ∀ i, Even (deg (w.graph C R street) (trim f) i)) :
    Board.Even G (Board.read T (raw f) x) := by
  intro v
  have e : Even (∑ j, C.degree (fun i => f (checkLink x v i)) (w.cp (trim f) x v) j) := by
    apply even_sum
    intro j _
    have t := ev (check x v j)
    rw [w.degree] at t
    exact t
  rw [C.cost,Fintype.sum_prod_type,Fintype.sum_bool] at e
  have a := Board.load_read tally T (raw f) x v
  rw [w.pin.count tally,w.pin.count tally] at a
  rw [Nat.even_iff] at e
  simp only [cp,trim,rail,raw] at e a
  omega

theorem decoded (tally : Board.Tally G) (good : Board.Good G)
    (ev : ∀ i, Even (deg (w.graph C R street) (trim f) i)) :
    ∃ a, Star.violations F a ≤ Star.score (Board.hit T F (raw f)) +
      ∑ x, ∑ v, clash (w.cp (trim f) x v) := by
  refine ⟨_,Board.round_cost T F (raw f) _ (fun x => ?_)⟩
  apply (good _ (read_even tally x ev)).trans
  apply sum_le_sum
  intro v _
  have a := Board.load_read tally T (raw f) x v
  rw [w.pin.count tally,w.pin.count tally,Fintype.sum_bool,Fintype.sum_bool] at a
  simp only [raw] at a
  simp only [clash,cp,trim,rail]
  split
  · rename_i z
    rw [z] at a
    rw [show _ = _ from add_comm 2 _] at a
    have eq := Nat.add_right_cancel a
    simp [eq]
  · simp

theorem row_degrees (i : Fin m) (j : Fin r) :
    deg (w.graph C R street) (trim f) (row i j) =
    R.degree (fun u => f (rowLink i u))
      (taps (fun u => Board.hit T F (raw f) (i,u)) (f (endLink i))) j := by
  have eq : rp T F (trim f) i =
      taps (fun u => Board.hit T F (raw f) (i,u)) (f (endLink i)) := by
    funext v
    cases v with
    | none => rfl
    | some a =>
      simp only [rp,taps,Board.hit,Board.bit,Board.bit_eq]
      rfl
  rw [w.degree,row,incidence,eq]
  rfl
end Fixture.Wiring
