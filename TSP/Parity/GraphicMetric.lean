module
public import TSP.Parity.Connected
public import TSP.Parity.UnitShortest

@[expose] public section
noncomputable section
namespace Fixture.Wiring
open Finset Journey UnitNet
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2400
variable {V E P L : Type} {n m k c r e u A B D H K b : ℕ} {G : Board.Shape V E P}
  {T : Board.Signed G k} {F : Star.Formula m n k}
  {C : Check c e} {R : Row r u}
  (w : Wiring T F L) (Z : Visit C A) (Y : Serve R B)
  [Fintype V] [Fintype E] [Fintype P] [Fintype L]
  [DecidableEq V] [DecidableEq L] [DecidableEq E] [DecidableEq P]

def budget (A B J r m b : ℕ) := baseline A J r m + (B+4)*m + 4*b

include Z Y in
theorem distances (root : City n m c r 4 V L)
    (same : Routing.RowsEqual w.mates F) (lim : Routing.Limited w.mates T F b)
    (full : Joined (w.graph C R street) (fun _ => 1)) :
    let d := matrix (w.graph C R street) (budget A B (Fintype.card V*n) r m b)
    Shortest (w.graph C R street) d ∧ Metric d := by
  let a : Fin n → Bool := fun _ => false
  obtain ⟨f,h,le⟩ := w.graphic_upper Z Y a same lim full root
  apply compute root h
  have y : Star.violations F a ≤ m := by
    have t : ∀ b : Star.Triple, Star.bad b ≤ 1 := by decide +kernel
    simpa [Star.violations,Star.score] using sum_le_card_nsmul (univ : Finset (Fin m))
      (fun i => Star.bad (fun j => Star.lit F a (i,j))) 1 (fun _ _ => t _)
  unfold budget
  have := Nat.mul_le_mul_left (B+4) y
  omega

include Z Y in
theorem graphic_realization (i : Fin m) (l : L) (tally : Board.Tally G) (good : Board.Good G)
    (bc : Base C A) (br : B+4 ≤ 42)
    (same : Routing.RowsEqual w.mates F) (lim : Routing.Limited w.mates T F b)
    (full : Joined (w.graph C R street) (fun _ => 1))
    (base : H * baseline A (Fintype.card V*n) r m = D*m)
    (low : K*(4*b+16) ≤ m)
    {d} (sh : Shortest (w.graph C R street) d)
    {x y} (near : d x y ≤ 1) : Realizes F D H 2 K d x y := by
  let N := w.graph C R street
  have md := metric_of_shortest sh
  have allowance : K*(4*b+2) ≤ m := (Nat.mul_le_mul_left K (by omega)).trans low
  constructor
  · intro a
    obtain ⟨f,h,c⟩ := w.graphic_upper Z Y a same lim full x
    obtain ⟨rr,t,e⟩ := to_tour sh x h
    obtain ⟨j,u,v⟩ := from_tour md t y
    have p : 2*fare d x j y ≤ baseline A (Fintype.card V*n) r m + 42*Star.violations F a + (4*b+2) := by
      have := Nat.mul_le_mul_right (Star.violations F a) br
      omega
    refine ⟨j,u,?_⟩
    nlinarith only [Nat.mul_le_mul_left (K*H) p,Nat.mul_le_mul_left K base.le,
      Nat.mul_le_mul_left H allowance]
  intro r o
  obtain ⟨j,t,u⟩ := close (d:=d) o
  obtain ⟨f,h,e⟩ := to_euler sh t
  obtain ⟨a,p⟩ := graphic_lower i l tally good bc h
  refine ⟨a,?_⟩
  rw [md.2.1 y x] at u
  rw [e] at p
  have h : K*2 ≤ m := by nlinarith only [low,Nat.zero_le K,Nat.zero_le (K*b)]
  nlinarith only [Nat.mul_le_mul_left (K*H) p,Nat.mul_le_mul_left K base.ge,
    Nat.mul_le_mul_left (2*K*H) (u.trans (Nat.add_le_add_left near _)),Nat.mul_le_mul_left H h]
end Fixture.Wiring
