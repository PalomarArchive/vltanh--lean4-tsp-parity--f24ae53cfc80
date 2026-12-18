module
public import TSP.Parity.GraphicBill

@[expose] public section
noncomputable section
namespace Fixture
open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
variable {c e r u : ℕ}

def copies (t : Star.Triple) := 1 + Star.bad t

structure Visit (C : Check c e) (A : ℕ) where
  use : Bool → Fin e → ℕ
  linked : ∀ b, C.Joined (use b)
  parity : ∀ b i, C.degree (use b) (choose b) i % 2 = 0
  price : ∀ b, 2*(∑ i, use b i) + 2 = A

structure Serve (R : Row r u) (extra : ℕ) where
  use : Star.Triple → Fin u → ℕ
  good : ∀ t, Star.bad t = 0 → R.Exit (use t) (taps t 1)
  bad : ∀ t, Star.bad t ≠ 0 → R.Joined (use t)
  parity : ∀ t i, R.degree (use t) (taps t (copies t)) i % 2 = 0
  price : ∀ t, 2*(∑ i, use t i) + Star.count3 t + 5*copies t ≤ 2*r+4+extra*Star.bad t

def visit6 : Visit ringCheck 14 where
  use := fun _ _ => 1
  linked := by unfold Box.Joined Box.Fixed;decide +kernel
  parity := by decide +kernel
  price := by decide +kernel

def visit8 : Visit checker 16 where
  use := through
  linked := check_joined
  parity := by decide +kernel
  price := by decide +kernel

def failed4 (t : Star.Triple) : Fin 6 → ℕ :=
  if t 0 then
    if t 1 then ![0,1,0,0,1,1] else ![1,0,0,0,1,1]
  else if t 1 then ![1,0,1,0,0,1] else ![1,0,1,1,0,1]

def failed6 (t : Star.Triple) : Fin 7 → ℕ :=
  ![2-(t 0).toNat,0,2-(t 2).toNat,2-(t 2).toNat,2,0,2]

def serve4 : Serve clique 6 where
  use := fun t => if Star.bad t = 0 then route4 t else failed4 t
  good := by intro t h;rw [ite_eq_left h];exact plan4.exits t h
  bad := by unfold Box.Joined Box.Fixed;decide +kernel
  parity := by decide +kernel
  price := by decide +kernel

def serve6 : Serve cubic 14 where
  use := fun t => if Star.bad t = 0 then route6 t else failed6 t
  good := by intro t h;rw [ite_eq_left h];exact plan6.exits t h
  bad := by unfold Box.Joined Box.Fixed;decide +kernel
  parity := by decide +kernel
  price := by decide +kernel
end Fixture
