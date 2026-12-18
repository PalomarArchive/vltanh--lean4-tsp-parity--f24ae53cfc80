module
public import TSP.Parity.SingleMatching
public import TSP.Parity.TreePacking
public import TSP.Parity.BoardMetric
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
noncomputable section
namespace Single
open Finset Dense.Draw
set_option maxHeartbeats 2500000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 2048

/-- Leaves, outer port vertices, intervening vertices and the middle port vertex. -/
def foot : Fin 19 → Fin 10 := ![0,0,0,1,1,1,7,7,2,2,2,3,3,3,8,8,4,4,4]
def parent : Fin 9 → Fin 10 := ![5,5,6,6,9,7,8,9,9]
def outlet : Fin 3 → Fin 10 := ![5,6,9]
def load (s : Fin 19 → ℕ) (t : Fin 9 → ℕ) (p : Fin 3 → ℕ) : Fin 10 → ℕ :=
  ![s 0+s 1+s 2+t 0, s 3+s 4+s 5+t 1, s 8+s 9+s 10+t 2,
    s 11+s 12+s 13+t 3, s 16+s 17+s 18+t 4,
    t 0+t 1+p 0+t 5, t 2+t 3+p 1+t 6,
    t 5+s 6+s 7+t 7, t 6+s 14+s 15+t 8, t 8+t 4+p 2+t 7]

theorem local_sum (s : Fin 19 → ℕ) (t : Fin 9 → ℕ) (p : Fin 3 → ℕ) (z : Fin 10 → ℕ) :
    ∑ i, load s t p i * z i =
      (∑ j, s j * z (foot j)) + (∑ j, t j * (z j.castSucc + z (parent j))) +
      ∑ j, p j * z (outlet j) := by
  simp [Fin.sum_univ_succ,load,foot,parent,outlet]
  ring

abbrev Row (k : ℕ) := Bool × Fin k
abbrev Vertex (k : ℕ) := Row k × Fin 10
abbrev Edge (k : ℕ) := Stub 19 k ⊕ (Row k × Fin 9)
abbrev Port (k : ℕ) := Row k × Fin 3
abbrev Link (k : ℕ) := Edge k ⊕ Port k
variable {k : ℕ}

def left : Edge k → Vertex k
  | .inl (i,j) => ((true,i),foot j)
  | .inr (r,j) => (r,j.castSucc)
def right (π : Pairing 19 k) : Edge k → Vertex k
  | .inl e => ((false,(π e).1),foot (π e).2)
  | .inr (r,j) => (r,parent j)
def pin (π : Pairing 19 k) (r : Row k) (j : Fin 19) : Link k :=
  .inl (.inl (if r.1 then (r.2,j) else π.symm (r.2,j)))
def twig (r : Row k) (j : Fin 9) : Link k := .inl (.inr (r,j))
def out (r : Row k) (j : Fin 3) : Link k := .inr (r,j)
def shape (π : Pairing 19 k) : Board.Shape (Vertex k) (Edge k) (Port k) :=
  ⟨left,right π,fun p => (p.1,outlet p.2),
    fun f v => load (f ∘ pin π v.1) (f ∘ twig v.1) (f ∘ out v.1) v.2⟩

theorem tally (π : Pairing 19 k) : Board.Tally (shape π) := by
  intro f z
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  have h (r : Row k) := local_sum (f ∘ pin π r) (f ∘ twig r) (f ∘ out r) (fun i => z (r,i))
  simp only [shape]
  simp_rw [h,sum_add_distrib]
  congr 1
  · congr 1
    · rw [Fintype.sum_prod_type,Fintype.sum_bool]
      simp only [Function.comp_apply,pin,↓reduceIte,Bool.false_eq_true]
      simp_rw [mul_add]
      rw [sum_add_distrib]
      congr 1
      · rw [Fintype.sum_prod_type]; rfl
      rw [← Equiv.sum_comp π.symm]
      simp only [Fintype.sum_prod_type,right,Equiv.apply_symm_apply]
    conv_rhs => rw [Fintype.sum_prod_type]
    rfl
  conv_rhs => rw [Fintype.sum_prod_type]
  rfl

theorem exits (π : Pairing 19 k) : Board.Exits (shape π) := by
  rintro R ⟨⟨r,i⟩,hi⟩
  by_contra! h
  have e (j : Fin 9) : (r,j.castSucc) ∈ R ↔ (r,parent j) ∈ R := h (twig r j)
  have p (j : Fin 3) : (r,outlet j) ∉ R := h (out r j)
  have a : (r,5) ∉ R := p 0
  have b : (r,6) ∉ R := p 1
  have c : (r,9) ∉ R := p 2
  have g : (r,7) ∉ R := mt (e 7).mp c
  have u : (r,8) ∉ R := mt (e 8).mp c
  fin_cases i
  · exact a ((e 0).mp hi)
  · exact a ((e 1).mp hi)
  · exact b ((e 2).mp hi)
  · exact b ((e 3).mp hi)
  · exact c ((e 4).mp hi)
  · exact a hi
  · exact b hi
  · exact g hi
  · exact u hi
  · exact c hi
end Single
