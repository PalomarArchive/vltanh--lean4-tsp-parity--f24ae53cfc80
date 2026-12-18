module
public import TSP.Parity.PortPairs

@[expose] public section
noncomputable section
namespace Routing
open Finset
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048
variable {V E P I : Type} {k m n g B : ℕ} {G : Board.Shape V E P}
  {T : Board.Signed G k} {r : Pairs k} {F : Star.Formula m n k} {D : Stems m}
  {a : Fin n → Bool}

structure Part (m n : ℕ) (V : Type) where
  stem : Fin m → Bool
  check : Fin n → V → Bool

namespace Part
variable (c : Part m n V)
def active (T : Board.Signed G k) (a : Fin n → Bool) (u : Contact n k) :=
  (u.2.1 == a u.1) && c.check u.1 (G.port (T.slots u.2))

def used (T : Board.Signed G k) (a : Fin n → Bool) : Tip m n k → Bool
  | .inl i => c.stem i
  | .inr u => c.active T a u

def tips (T : Board.Signed G k) (a : Fin n → Bool) := univ.filter (c.used T a · = true)

def Valid (D : Stems m) (T : Board.Signed G k) (F : Star.Formula m n k) (a : Fin n → Bool) :=
  ((∃ i, c.stem i = true) ∨ ∃ x v, c.check x v = true) ∧
  (∀ i, c.stem i = c.stem (D.other i)) ∧
  (∀ x, Constant T (a x) (c.check x)) ∧
  ∀ i, Even ((c.stem i).toNat + ∑ j, (c.active T a (F (i,j))).toNat)

def Apart (c' : Part m n V) :=
  (∀ i, c.stem i = true → c'.stem i ≠ true) ∧
  ∀ x v, c.check x v = true → c'.check x v ≠ true

theorem mem (i : Tip m n k) : i ∈ c.tips T a ↔ c.used T a i = true :=
  ⟨fun m => (mem_filter.mp m).2,fun b => mem_filter.mpr ⟨mem_univ _,b⟩⟩

theorem closed (h : c.Valid D T F a) (res : Respects T r) :
    (layout D r F).Paired (c.tips T a) := by
  rintro (i|⟨x,q⟩)
  · simp [mem,layout,pair,used,h.2.1 i]
  simp only [mem,layout,pair,used,active,Bool.and_eq_true,
    beq_iff_eq,r.polarity]
  rintro ⟨eq,y⟩
  rw [← res q (c.check x) (eq.symm ▸ h.2.2.1 x)]
  exact ⟨eq,y⟩

theorem even (h : c.Valid D T F a) : Layout.EvenRows (place F) (c.tips T a) := by
  intro y
  let v : Tip m n k → ℕ := fun t => if place F t = y then (c.used T a t).toNat else 0
  have e : ((c.tips T a).filter fun t => place F t = y).card = ∑ t, v t := by
    rw [tips,filter_filter,card_filter]
    apply sum_congr rfl
    intro t _
    cases ht : c.used T a t <;> simp [v,ht]
  rw [e,Fintype.sum_sum_type,← Equiv.sum_comp F (fun p => v (.inr p)),Fintype.sum_prod_type]
  simp only [v,place,used,Equiv.symm_apply_apply,← ite_sum_zero,Finset.sum_ite_eq',mem_univ,↓reduceIte]
  rw [sum_eq_single_of_mem y (mem_univ _) (fun i _ h => by simp [h])]
  simpa using h.2.2.2 y

theorem disjoint {d : Part m n V} (h : c.Apart d) :
    Disjoint (c.tips T a) (d.tips T a) := by
  apply disjoint_left.mpr
  rintro (i|u) b t
  · exact h.1 i (mem_filter.mp b).2 (mem_filter.mp t).2
  exact h.2 _ _ (Bool.and_eq_true_iff.mp (mem_filter.mp b).2).2
    (Bool.and_eq_true_iff.mp (mem_filter.mp t).2).2

variable [Fintype V]
def region (x : Fin n) := univ.filter (c.check x · = true)

theorem silent (h : c.Valid D T F a) (empty : ¬(c.tips T a).Nonempty) :
    ∃ x, (c.region x).Nonempty := by
  rcases h.1 with ⟨i,t⟩|⟨x,v,u⟩
  · exact (empty ⟨.inl i,mem_filter.mpr ⟨mem_univ _,t⟩⟩).elim
  exact ⟨x,v,mem_filter.mpr ⟨mem_univ _,u⟩⟩

theorem isolated (h : c.Valid D T F a) (empty : ¬(c.tips T a).Nonempty) (x : Fin n)
    (ne : (c.region x).Nonempty) :
    Board.Closed G (fun e => T.sign e == a x) (c.region x) := by
  refine ⟨ne,?_⟩
  rintro (e|p) b
  · simp [Board.internal,region,h.2.2.1 x e (beq_iff_eq.mp b)]
  obtain ⟨q,rfl⟩ := T.slots.surjective p
  intro mem
  exact empty ⟨.inr (x,q),mem_filter.mpr ⟨mem_univ _,Bool.and_eq_true_iff.mpr
    ⟨T.polarity q ▸ b,(mem_filter.mp mem).2⟩⟩⟩
end Part
end Routing
