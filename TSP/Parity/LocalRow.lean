module
public import TSP.Parity.Piece

@[expose] public section
noncomputable section
namespace Fixture
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {c e : ℕ}

def clique : Row 4 6 where
  link := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  port := fun j => j.elim 3 Fin.castSucc

def cubic : Row 6 7 where
  link := ![(0,1),(0,5),(1,4),(2,4),(2,5),(3,4),(3,5)]
  port := fun j => j.elim 3 (fun i => i.castSucc.castSucc.castSucc)

def route4 (t : Star.Triple) : Fin 6 → ℕ :=
  if t 0 then
    if t 1 then ![1,0,0,0,0,1] else ![1,0,0,1,0,1]
  else if t 1 then ![1,1,0,0,0,1] else ![1,1,0,0,1,0]

def route6 (t : Star.Triple) : Fin 7 → ℕ :=
  if t 0 then
    if t 1 then ![0,1,1,0,1,1,0] else ![1,0,1,1,1,0,1]
  else if t 1 then ![1,1,0,1,1,1,0] else ![1,1,1,1,0,0,1]

structure Cover (R : Row c e) where
  use : Star.Triple → Fin e → ℕ
  exactDeg : ∀ t, Star.bad t = 0 → ∀ v, R.degree (use t) (taps t 1) v = 2
  exits : ∀ t, Star.bad t = 0 → R.Exit (use t) (taps t 1)

theorem cap4 : clique.Cap 4 := by unfold Box.Cap; decide +kernel
theorem cap6 : cubic.Cap 3 := by unfold Box.Cap; decide +kernel

def plan4 : Cover clique where
  use := route4
  exactDeg := by decide +kernel
  exits := by unfold Box.Exit Box.Fixed; decide +kernel

def plan6 : Cover cubic where
  use := route6
  exactDeg := by decide +kernel
  exits := by unfold Box.Exit Box.Fixed; decide +kernel

def middle : Stem 1 0 where
  link := Fin.elim0
  port := fun _ => 0

/-- Each side of the cycle is a forced path of length three. -/
def ringCheck : Check 6 6 where
  link := ![(0,2),(2,3),(3,1),(0,4),(4,5),(5,1)]
  port := fun i => if i.1 then 0 else 1

def street : Stem 4 3 where
  link := ![(0,1),(1,2),(2,3)]
  port := fun b => if b then 0 else 3

theorem mid (f : Fin 0 → ℕ) (p : Bool → ℕ) (i) :
    middle.degree f p i = p true + p false := by
  have : i = 0 := Subsingleton.elim _ _
  simp [Box.degree,Box.charge,middle,UnitNet.pt,this]
end Fixture
