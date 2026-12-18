module
public import TSP.Parity.GraphLabels

@[expose] public section
noncomputable section
open Finset
namespace TSP.Parity.PortGraph.Layout
variable {V : Type} [Fintype V] [DecidableEq V] {G : PortGraph V} {p n b : ℕ}
  (L : Layout G p n)

theorem mass_bound (S : Finset (Fin n)) :
    2 * (L.collect S).card ≤ G.mass (L.collect S) + 2*S.card := by
  have h := sum_le_sum (s:=S) fun i _ => L.blocks.dense i
  change (∑ i ∈ S, 2*(L.piece i).card) ≤ ∑ i ∈ S, (G.mass (L.piece i) + 2) at h
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_comm S.card 2] at h
  rw [collect,card_biUnion (L.dis S)]
  apply h.trans
  apply Nat.add_le_add_right
  unfold mass
  rw [sum_biUnion (L.dis S)]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro x _
  exact sum_le_sum_of_subset_of_nonneg (subset_biUnion_of_mem L.piece hi)
    (fun _ _ _ => Nat.zero_le _)

theorem star_mass (x : Fin p) :
    let S := touch L.f x
    2 * (L.collect S).card ≤ G.mass (insert (L.pin x) (L.collect S)) := by
  intro S
  have t : S.card ≤ ∑ y ∈ L.collect S, G.edges (L.pin x) y := by
    rw [collect,sum_biUnion (L.dis S)]
    rw [show S.card = ∑ _i ∈ S, (1:ℕ) by simp]
    exact sum_le_sum fun i hi => (mem_filter.mp hi).2
  rw [G.mass_add _ (L.outside _ _)]
  have := L.mass_bound S
  omega

def support (a : Fin p × Fin p) :=
  insert (L.pin a.2) (insert (L.pin a.1) (L.collect (touch L.f a.1)))

theorem collision_cycle {a : Fin p × Fin p} (ne : a.1 ≠ a.2)
    (h : 2 ≤ boundary L.e L.f a.1 a.2) : G.Cyclic (L.support a) := by
  let S := touch L.f a.1
  let R := insert (L.pin a.1) (L.collect S)
  have out : L.pin a.2 ∉ R := by simp [R,L.outside,L.inj.eq_iff,Ne.symm ne]
  have d : 2 ≤ ∑ y ∈ R, G.edges (L.pin a.2) y := by
    rw [sum_insert (L.outside S a.1),G.symm _ (L.pin a.1),collect,sum_biUnion (L.dis S)]
    exact h
  apply G.cyclic _ (insert_nonempty _ _)
  change 2 * (insert (L.pin a.2) R).card ≤ G.mass (insert (L.pin a.2) R)
  rw [G.mass_add R out,card_insert_of_notMem out]
  have c : R.card = (L.collect S).card + 1 := card_insert_of_notMem (L.outside S _)
  have r : 2*(L.collect S).card ≤ G.mass R := L.star_mass a.1
  omega

theorem support_mem {a : Fin p × Fin p} {v : V} (h : v ∈ L.support a) :
    (∃ x ∈ ends a, L.pin x = v) ∨ (∃ i ∈ touch L.f a.1, v ∈ L.piece i) := by
  rw [support,mem_insert,mem_insert,collect,mem_biUnion] at h
  rcases h with rfl|rfl|h
  · exact Or.inl ⟨a.2,by simp [ends],rfl⟩
  · exact Or.inl ⟨a.1,by simp [ends],rfl⟩
  exact Or.inr h

theorem support_disjoint {a c : Fin p × Fin p}
    (h : Disjoint (ends a) (ends c) ∧ Disjoint (touch L.f a.1) (touch L.f c.1)) :
    Disjoint (L.support a) (L.support c) := by
  apply disjoint_left.mpr
  intro v va vc
  rcases L.support_mem va with ⟨x,hx,rfl⟩|⟨i,hi,vi⟩ <;>
    rcases L.support_mem vc with ⟨y,hy,ey⟩|⟨j,hj,vj⟩
  · exact disjoint_left.mp h.1 hx (L.inj ey ▸ hy)
  · exact L.away j x vj
  · exact L.away i y (ey.symm ▸ vi)
  · have ne : i ≠ j := fun e => disjoint_left.mp h.2 hi (e.symm ▸ hj)
    exact disjoint_left.mp (L.blocks.sep i j ne) vi vj

theorem pack (bound : G.PackingBound b) (Q : Finset (Fin p × Fin p)) (a : Packing L.e L.f Q) :
    Q.card ≤ b := by
  classical
  have inj : Set.InjOn L.support ↑Q := by
    intro i hi j hj eq
    by_contra ne
    have h := L.support_disjoint (a.2 hi hj ne)
    rw [← eq,disjoint_self] at h
    exact (insert_nonempty _ _).ne_empty h
  rw [← card_image_of_injOn inj]
  apply bound
  · intro R h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact L.collision_cycle (a.1 i hi).1 (a.1 i hi).2
  intro R h S u ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp u
  exact L.support_disjoint (a.2 hi hj (fun e => ne (congrArg L.support e)))

end TSP.Parity.PortGraph.Layout
