module
public import TSP.Parity.Projected

@[expose] public section
noncomputable section
namespace Fixture.Wiring
open Finset Journey UnitNet
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048
variable {V E P L : Type} {n m k c r s e u h b : ℕ} {G : Board.Shape V E P}
  {T : Board.Signed G k} {F : Star.Formula m n k}
  {w : Wiring T F L} {C : Check c e} {R : Row r u} {S : Stem s h}
  {f : Road n m e u h V E P L → ℕ} {a : Fin n → Bool}

theorem limited (bound : Routing.Limited w.mates T F b)
    (select : ∀ x i, T.sign i = a x → 0 < f (rail x i))
    (M : Finset (City n m c r s V L))
    (p : ∀ z, Stable (w.graph C R S) f z → (∀ v ∈ M, z v = false) → Pattern w C R a z) :
    UnitNet.Limited (w.graph C R S) f (b+M.card) := by
  classical
  intro Q ok dis
  let good (U : Finset (City n m c r s V L)) := Disjoint U M
  let z (U : Finset (City n m c r s V L)) (v) := decide (v ∈ U)
  have lo : (Q.filter good).card ≤ b := by
    apply bound a _ _ (fun U => project C R (z U))
    · intro U h
      obtain ⟨u,d⟩ := mem_filter.mp h
      have st : Stable (w.graph C R S) f (z U) := by
        intro i hi
        simp [z,(ok U u).2 i hi]
      obtain ⟨v,hv⟩ := (ok U u).1
      exact projects (p _ st (fun _ e => decide_eq_false (fun t => disjoint_left.mp d t e)))
        st select ⟨v,decide_eq_true hv⟩
    intro U hu W hw ne
    have diff (v) (i : z U v = true) (j : z W v = true) : False :=
      disjoint_left.mp (dis (mem_filter.mp hu).1 (mem_filter.mp hw).1 ne)
        (of_decide_eq_true i) (of_decide_eq_true j)
    exact ⟨fun _ => diff _,fun _ _ => diff _⟩
  let A := Q.filter fun U => ¬good U
  have hi : A.card ≤ M.card := by
    have sep : (A : Set (Finset (City n m c r s V L))).PairwiseDisjoint (fun U => U ∩ M) := by
      intro U hu W hw ne
      exact (dis (mem_filter.mp hu).1 (mem_filter.mp hw).1 ne).mono inter_subset_left inter_subset_left
    have sub : A.biUnion (fun U => U ∩ M) ⊆ M := by
      intro x hx
      obtain ⟨U,_,y⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp y).2
    apply le_trans _ (card_le_card sub)
    rw [card_biUnion sep]
    simpa using sum_le_sum (s:=A) (f:=fun _ => 1) (g:=fun U => (U ∩ M).card) (fun U h =>
      card_pos.mpr (by
        obtain ⟨x,y,z⟩ := not_disjoint_iff.mp (mem_filter.mp h).2
        exact ⟨x,mem_inter.mpr ⟨y,z⟩⟩))
  exact (card_filter_add_card_filter_not (s:=Q) good).symm.trans_le (Nat.add_le_add lo hi)

def errors (F : Star.Formula m n k) (a : Fin n → Bool) :=
  univ.filter fun i => Star.bad (bits F a i) ≠ 0

theorem count_errors (F : Star.Formula m n k) (a : Fin n → Bool) :
    (errors F a).card = Star.violations F a := by
  rw [errors,card_filter]
  apply sum_congr rfl
  intro i _
  change (if Star.bad (bits F a i) ≠ 0 then 1 else 0) = Star.bad (bits F a i)
  unfold Star.bad
  split_ifs <;> omega
end Fixture.Wiring
