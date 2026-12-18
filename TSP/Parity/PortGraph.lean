module
public import TSP.Parity.Density
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section
noncomputable section
open Finset
namespace TSP.Parity

/-- The entries count parallel edges and the number of ports at each vertex. -/
structure PortGraph (V : Type) [Fintype V] where
  edges : V → V → ℕ
  ports : V → ℕ
  symm : ∀ x y, edges x y = edges y x
  loopless : ∀ x, edges x x = 0
  degree : ∀ x, ports x + (∑ y, edges x y) = 4

namespace PortGraph
variable {V : Type} [Fintype V] (G : PortGraph V)

def count := ∑ v, G.ports v

/-- A bit on each edge or port is specified by the multiplicity of ones. -/
def Good : Prop :=
  ∀ (t : V → V → ℕ) (l : V → ℕ), (∀ x y, t x y = t y x) →
    (∀ x y, t x y ≤ G.edges x y) → (∀ x, l x ≤ G.ports x) →
    let w := fun x => l x + ∑ y, t x y
    (∀ x, Even (w x)) →
      min (∑ x, l x) (G.count - ∑ x, l x) ≤ #{x | w x = 2}

theorem single (hp : 8 ≤ G.count) (good : G.Good) (x : V) : G.ports x ≤ 1 := by
  classical
  by_contra! h
  let l (v : V) := if v = x then 2 else 0
  have u : ∀ v, l v ≤ G.ports v := by
    intro v; by_cases e : v = x <;> simp [l,e]; omega
  have t := good (fun _ _ => 0) l (by intros; rfl) (by intros; exact Nat.zero_le _) u
  have a := t (by intro v; by_cases e : v = x <;> simp [e,l])
  simp [l] at a
  rw [show univ.filter (fun y => y = x) = {x} by ext; simp,card_singleton] at a
  omega

def simple (S : Finset V) : SimpleGraph S where
  Adj x y := 0 < G.edges x y
  symm := ⟨fun x y h => (G.symm x y) ▸ h⟩
  loopless := ⟨fun x => by simp [G.loopless]⟩

/-- Parallel edges give a cycle of length two. Longer cycles are walks
in the simple graph induced by the same vertices. -/
def Cyclic (S : Finset V) : Prop :=
  (∃ x ∈ S, ∃ y ∈ S, 2 ≤ G.edges x y) ∨
    ∃ x : S, ∃ c : (G.simple S).Walk x x, c.IsCycle

def PackingBound (b : ℕ) : Prop :=
  ∀ Q : Finset (Finset V), (∀ R ∈ Q, G.Cyclic R) →
    (Q : Set (Finset V)).PairwiseDisjoint id → Q.card ≤ b

def mass (S : Finset V) := ∑ x ∈ S, ∑ y ∈ S, G.edges x y

theorem cyclic (S : Finset V) (ne : S.Nonempty) (large : 2*S.card ≤ G.mass S) :
    G.Cyclic S := by
  classical
  refine or_iff_not_imp_left.mpr fun h => ?_
  push Not at h
  have : Nonempty S := ne.to_subtype
  let g := G.simple S
  have eq : G.mass S = 2 * g.edgeFinset.card := by
    rw [g.two_mul_card_edgeFinset, card_filter,Fintype.sum_prod_type,mass]
    rw [← sum_finset_coe (fun x => ∑ y ∈ S, G.edges x y)]
    apply sum_congr rfl
    intro x _
    rw [← sum_finset_coe]
    apply sum_congr rfl
    intro y _
    have a := h x x.property y y.property
    split
    · next e => change 0 < G.edges x y at e; omega
    · next e => change ¬0 < G.edges x y at e; omega
  rw [eq] at large
  apply SimpleGraph.exists_isCycle_of_card_le
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    SimpleGraph.card_edgeSet,Fintype.card_coe]
  exact Nat.le_of_mul_le_mul_left large (by decide)

variable [DecidableEq V]

theorem mass_add (S : Finset V) {x : V} (hx : x ∉ S) :
    G.mass (insert x S) = G.mass S + 2 * ∑ y ∈ S, G.edges x y := by
  simp only [mass,sum_insert hx,G.loopless,sum_add_distrib,zero_add]
  rw [show (∑ y ∈ S, G.edges y x) = ∑ y ∈ S, G.edges x y from
    sum_congr rfl fun y _ => G.symm y x]
  omega

/-- Each part contains at least its size minus one internal edges.
No edge joins distinct parts. -/
structure Parts (U : Finset V) (n : ℕ) where
  part : Fin n → Finset V
  cover : univ.biUnion part = U
  sep : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  dense : ∀ i, 2*(part i).card ≤ G.mass (part i) + 2
  closed : ∀ i, ∀ x ∈ part i, ∀ y ∈ U, 0 < G.edges x y → y ∈ part i

theorem grow (U : Finset V) (hu : U.Nonempty) :
    ∃ S ⊆ U, S.Nonempty ∧ 2*S.card ≤ G.mass S + 2 ∧
      ∀ x ∈ S, ∀ y ∈ U, 0 < G.edges x y → y ∈ S := by
  let F := U.powerset.filter fun S => 2*S.card ≤ G.mass S + 2
  obtain ⟨x,hx⟩ := hu
  have m : {x} ∈ F := by simp [F,hx]
  obtain ⟨S,a,maximal⟩ := exists_max_image F Finset.card ⟨_,m⟩
  obtain ⟨sub,dense⟩ := mem_filter.mp a
  have inc := mem_powerset.mp sub
  refine ⟨S,inc,card_pos.mp ((card_pos.mpr (singleton_nonempty _)).trans_le
    (maximal {x} m)),dense,?_⟩
  intro u h y hy z
  by_contra out
  have p := single_le_sum (f:=fun u => G.edges y u) (fun _ _ => Nat.zero_le _) h
  rw [G.symm y u] at p
  have a : insert y S ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hy inc),?_⟩
    rw [G.mass_add S out,card_insert_of_notMem out]
    omega
  have b := maximal _ a
  rw [card_insert_of_notMem out] at b
  omega

theorem parts (U : Finset V) : ∃ n, Nonempty (G.Parts U n) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|h
    · exact ⟨0,⟨Fin.elim0,by simp,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
        fun i => Fin.elim0 i⟩⟩
    obtain ⟨S,sub,ne,dense,closed⟩ := G.grow U h
    have lt : U \ S ⊂ U := by
      obtain ⟨x,hx⟩ := ne
      exact ⟨sdiff_subset,fun u => (mem_sdiff.mp (u (sub hx))).2 hx⟩
    obtain ⟨n,⟨B⟩⟩ := ih _ lt
    have inside (i : Fin n) : B.part i ⊆ U \ S := by
      exact (subset_biUnion_of_mem B.part (mem_univ _)).trans B.cover.subset
    refine ⟨n+1,⟨Fin.cons S B.part,?_,?_,?_,?_⟩⟩
    · ext y
      simp only [mem_biUnion,mem_univ,true_and,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ]
      have e : (∃ i, y ∈ B.part i) ↔ y ∈ U ∧ y ∉ S := by
        simpa using (show y ∈ univ.biUnion B.part ↔ y ∈ U \ S by rw [B.cover])
      rw [e]; exact ⟨fun h => h.elim (@sub y) And.left, fun u => or_iff_not_imp_left.mpr
        (fun n => ⟨u,n⟩)⟩
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp at h ⊢
      · exact (sdiff_disjoint.symm.mono_right (inside _))
      · exact (sdiff_disjoint.mono_left (inside _))
      · exact B.sep _ _ h
    · intro i
      cases i using Fin.cases <;> simp [dense,B.dense]
    · intro i
      cases i using Fin.cases with
      | zero => simpa using closed
      | succ i =>
        simp only [Fin.cons_succ]
        intro x hx y hy edge
        apply B.closed i x hx y _ edge
        exact mem_sdiff.mpr ⟨hy,fun a => (mem_sdiff.mp (inside i hx)).2
          (closed y a x (mem_sdiff.mp (inside i hx)).1 (by rw [G.symm]; exact edge))⟩
end PortGraph
end TSP.Parity
