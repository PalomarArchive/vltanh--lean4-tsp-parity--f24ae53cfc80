module
public import TSP.Parity.UnitRead
public import TSP.Gadgets

@[expose] public section
noncomputable section
namespace Fixture
open Finset UnitNet
set_option maxHeartbeats 1500000
variable {I : Type} {c e : ℕ}

structure Box (I : Type) (c e : ℕ) where
  link : Fin e → Fin c × Fin c
  port : I → Fin c

namespace Box
variable (G : Box I c e) (f : Fin e → ℕ) (p : I → ℕ)
def Fixed (z : Fin c → Bool) :=
  ∀ i, 0 < f i → z (G.link i).1 = z (G.link i).2
def Joined := ∀ z, G.Fixed f z → ∀ x y, z x = z y
def Exit := ∀ z, G.Fixed f z → (∀ i, 0 < p i → z (G.port i) = false) →
    ∀ x, z x = false

variable [Fintype I]
def charge (z : Fin c → ℕ) :=
  (∑ i, f i * (z (G.link i).1 + z (G.link i).2)) + ∑ i, p i * z (G.port i)
def degree (v : Fin c) := G.charge f p (fun i => pt i v)
def Cap (b : ℕ) := ∀ v, G.degree (fun _ => 1) (fun _ => 1) v ≤ b

theorem total (z : Fin c → ℕ) :
    (∑ v, G.degree f p v * z v) = G.charge f p z := by
  simp only [degree,charge,add_mul,sum_mul,mul_assoc]
  rw [sum_add_distrib,sum_comm,sum_comm (s:=univ (α:=Fin c)) (t:=univ (α:=I))]
  simp [pt,sum_add_distrib,ite_mul,← mul_sum]

theorem cost : (∑ v, G.degree f p v) = 2*(∑ i, f i) + ∑ i, p i := by
  simpa [charge,mul_comm,mul_sum,sum_mul] using G.total f p (fun _ => 1)

theorem even_piece {z : Fin c → Bool} (h : G.Fixed f z)
    (a : ∀ v, Even (G.degree f p v)) :
    Even (∑ i, p i * (z (G.port i)).toNat) := by
  have u : Even (∑ v, G.degree f p v * (z v).toNat) :=
    even_sum _ (fun v _ => (a v).mul_right _)
  rw [G.total,charge,Nat.even_add] at u
  apply u.mp
  apply even_sum
  intro i _
  by_cases n : 0 < f i
  · rw [h i n]
    exact Even.mul_left ⟨_,rfl⟩ _
  simp [Nat.eq_zero_of_not_pos n]

end Box

abbrev Check (c e : ℕ) := Box (Bool × Bool) c e
abbrev Row (c e : ℕ) := Box (Option Star.I) c e
abbrev Stem (c e : ℕ) := Box Bool c e

def choose (b : Bool) (u : Bool × Bool) := (u.1 == b).toNat
def taps (t : Star.Triple) (s : ℕ) : Option Star.I → ℕ
  | none => s
  | some i => (t i).toNat

def pure (p : Bool × Bool → ℕ) := ∃ b, p = choose b

theorem row_parity (R : Row c e) (f : Fin e → ℕ) (t : Star.Triple) (s : ℕ)
    (h : ∀ v, Even (R.degree f (taps t s) v)) : Even (Star.count3 t + s) := by
  have a := even_sum _ (s:=univ) (fun v _ => h v)
  rw [R.cost,Nat.even_add,Fintype.sum_option] at a
  rw [add_comm]
  simpa [Fin.sum_univ_three,taps,Star.count3] using a.mp (even_two.mul_right _)
end Fixture
