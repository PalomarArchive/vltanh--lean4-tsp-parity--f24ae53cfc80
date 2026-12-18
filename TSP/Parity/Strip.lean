module
public import TSP.Parity.GraphicRow

@[expose] public section
noncomputable section
namespace Fixture
open Finset UnitNet Journey
set_option maxHeartbeats 1500000
variable {X E : Type} [Fintype X] [Fintype E] [DecidableEq X]
  {G : Net X E} {g f : E → ℕ}

theorem incidence_cost (G : Net X E) (one : ∀ i, G.w i = 1) (f : E → ℕ) :
    (∑ v, deg G f v) = 2*spend G f := by
  unfold deg ends spend
  rw [sum_comm]
  simp [pt,one,← mul_sum,sum_add_distrib,mul_comm,sum_mul]

theorem even_degrees (h : ∀ v, Even (deg G f v)) (z : X → ℕ) : ends G f z % 2 = 0 := by
  have eq : (∑ v, deg G f v * z v) = ends G f z := by
    unfold deg ends
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    simp [pt,add_mul,sum_add_distrib,ite_mul,← mul_sum]
  rw [← eq,← Nat.even_iff]
  exact even_sum _ (fun v _ => (h v).mul_right _)

theorem strip (one : ∀ i, G.w i = 1) (v : X) (eu : Euler G f) (z : E → ℕ)
    (eq : ∀ i, f i = g i + 2*z i) :
    (∀ x, Even (deg G g x)) ∧ ∃ p, Paid G g v p ∧
      (∑ x, (deg G g x + 4*p x)) ≤ 2*spend G f := by
  constructor
  · intro x
    let a := fun i => pt i x
    have e : ends G f a = ends G g a + 2 * ends G z a := by
      simp only [ends,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [eq];ring
    have h := eu.1 a
    change Even (ends G g a)
    rw [Nat.even_iff]
    omega
  let D := univ.filter fun i => 0 < z i
  obtain ⟨p,paid,t⟩ := credits G g v D (by
    intro c stable h root x
    rw [← root]
    apply eu.2 c
    intro i hi
    rw [eq] at hi
    by_cases a : 0 < g i
    · exact stable i a
    exact h i (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  refine ⟨p,paid,?_⟩
  have c : D.card ≤ ∑ i, z i := by
    unfold D
    rw [card_filter]
    apply sum_le_sum
    intro i _
    split <;> omega
  rw [sum_add_distrib,← mul_sum,incidence_cost G one]
  simp only [spend,one,mul_one,eq,sum_add_distrib,← mul_sum]
  omega
end Fixture
