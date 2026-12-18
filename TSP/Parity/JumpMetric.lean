module
public import TSP.Parity.Compare
public import TSP.Parity.Jump
public import TSP.Parity.UnitAssign

@[expose] public section
noncomputable section
namespace Fixture.Wiring
open Journey UnitNet
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
variable {V E P L : Type} {n m k r u b D K : ℕ} {G : Board.Shape V E P}
  {T : Board.Signed G k} {F : Star.Formula m n k}
  {w : Wiring T F L} {R : Row r u}
  [Fintype V] [Fintype E] [Fintype P] [Fintype L]
  [DecidableEq V] [DecidableEq L] [DecidableEq E] [DecidableEq P]

theorem jump_realization (i : Fin m) (tally : Board.Tally G) (full : Board.Full G)
    (Y : Cover R) (size : r ≤ 6) (limit : Routing.Limited w.mates T F b)
    (sz : 3 ≤ Fintype.card (City n m 8 r 1 V L))
    (base : 4*Fintype.card (City n m 8 r 1 V L) = D*m) (low : K*(4*b+16) ≤ m)
    (x y : City n m 8 r 1 V L) :
    Fixture.Realizes F D 1 4 K (two (w.graph checker R middle)) x y := by
  let N := w.graph checker R middle
  have := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card (City n m 8 r 1 V L) by omega)
  constructor
  · intro a
    obtain ⟨l,o,c⟩ := w.offer Y a limit x
    obtain ⟨j,t,h⟩ := from_tour (metric N) o y
    have u := Nat.mul_le_mul_left (Star.violations F a) (show r+1 ≤ 7 by omega)
    refine ⟨j,t,?_⟩
    have le : 4*fare (two N) x j y ≤ D*m + 42*Star.violations F a + (4*b+16) := by
      have := bounded N x y
      change fare (two N) x l x ≤ _ at c
      omega
    nlinarith only [low,Nat.mul_le_mul_left K le]
  intro l o
  obtain ⟨j,t,h⟩ := close (d:=two N) o
  obtain ⟨f,d,c,g,e,v⟩ := lower N t
  obtain ⟨a,z⟩ := jump_bound i tally full sz g
  refine ⟨a,?_⟩
  have l1 : D*m + 2*Star.violations F a ≤ 4*fare (two N) x l y + 8 := by
    have := bounded N y x
    omega
  nlinarith only [low,Nat.mul_le_mul_left K l1,Nat.zero_le (K*b),Nat.zero_le K]
end Fixture.Wiring
