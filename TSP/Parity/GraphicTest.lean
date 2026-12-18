module
public import TSP.Parity.GraphicMetric

@[expose] public section
noncomputable section
namespace Fixture.Wiring
open Finset UnitNet Journey
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 3400
variable {V E P L : Type} {n m k c r e u A B D H K b M p q : ℕ}
  {G : Board.Shape V E P} {T : Board.Signed G k} {F : Star.Formula m n k}
  {C : Check c e} {R : Row r u}
  (w : Wiring T F L)
  [Fintype V] [Fintype E] [Fintype P] [Fintype L]
  [DecidableEq V] [DecidableEq L] [DecidableEq E] [DecidableEq P]

def Output (C : Check c e) (R : Row r u) (p q A B D H K b M : ℕ) (yes no : Prop) :=
  let t := budget A B (Fintype.card V*n) r m b
  let d := matrix (w.graph C R street) t
  Metric d ∧ Graphic d ∧ Degree d 1 M ∧
  Fintype.card (City n m c r 4 V L) ≤ 90*m ∧ t ≤ 250*m ∧
  (∃ x y, x ≠ y ∧ d x y = 1) ∧
  ∀ x y, d x y ≤ 1 → Test p q D H 2 K m yes no d x y

theorem output {yes no} (Z : Visit C A) (Y : Serve R B)
    (tally : Board.Tally G) (good : Board.Good G) (ex : Board.Exits G)
    (bc : Base C A) (br : B+4 ≤ 42) (hc : C.Joined (fun _ => 1))
    (hr : R.Joined (fun _ => 1)) (cc : C.Cap M) (cr : R.Cap M) (cm : 2 ≤ M)
    (same : Routing.RowsEqual w.mates F) (lim : Routing.Limited w.mates T F b)
    (con : Linked F) (base : H * baseline A (Fintype.card V*n) r m = D*m)
    (hm : 0 < m) (low : K*(4*b+16) ≤ m)
    (sz : Fintype.card (City n m c r 4 V L) ≤ 90*m) (bd : budget A B (Fintype.card V*n) r m b ≤ 250*m)
    (ratio : p*D < q*(D+H)) (prec : K = precision p q H) (source : Promise F K yes no) :
    w.Output C R p q A B D H K b M yes no := by
  let i : Fin m := ⟨0,hm⟩
  let l := (w.dup.symm i).1
  let N := w.graph C R street
  let d := matrix N (budget A B (Fintype.card V*n) r m b)
  have full := graph_joined w tally good ex con hc hr
  obtain ⟨sh,md⟩ := w.distances Z Y (stem l 0) same lim full
  refine ⟨md,graphic (fun _ => rfl) sh,degree_graphic sh
    (w.cap _ _ _ cc cr (fun i => (street_cap i).trans cm)),sz,bd,?_,?_⟩
  · let j : Road n m e u 3 V E P L := stemLink l 0
    have ne : N.a j ≠ N.b j := by simp [N,j,graph,link,street,stemLink,stem]
    have a : d (N.a j) (N.b j) ≤ 1 := by
      have t := sh.2 _ _ _ _ (.edge j)
      rw [spend_unit] at t
      exact t
    exact ⟨_,_,ne,le_antisymm a (Nat.pos_of_ne_zero (mt (md.1 _ _).mp ne))⟩
  intro x y near
  exact transfer hm prec ratio source
    (w.graphic_realization Z Y i l tally good bc br same lim full base low sh near)
end Fixture.Wiring
