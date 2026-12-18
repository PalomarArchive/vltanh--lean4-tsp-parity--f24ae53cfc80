module
public import TSP.Parity.PortGraph

@[expose] public section
noncomputable section
open Finset
namespace TSP.Parity.PortGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : PortGraph V} {p n : ℕ}

def free (G : PortGraph V) := univ.filter fun x => G.ports x = 0

structure Layout (G : PortGraph V) (p n : ℕ) where
  pin : Fin p → V
  inj : Function.Injective pin
  one : ∀ i, G.ports (pin i) = 1
  full : ∀ x, x ∉ G.free → ∃ i, pin i = x
  blocks : G.Parts G.free n

theorem layout (hp : 8 ≤ G.count) (good : G.Good) :
    ∃ n, Nonempty (Layout G G.count n) := by
  let S := univ.filter fun x => G.ports x = 1
  have card : Fintype.card S = G.count := by
    rw [Fintype.card_coe, count]
    unfold S
    rw [card_filter]
    exact sum_congr rfl fun x _ => by have := G.single hp good x; split <;> omega
  let r := Fintype.equivFinOfCardEq card
  obtain ⟨n,b⟩ := G.parts G.free
  refine ⟨n,⟨fun i => (r.symm i).val,fun i j e => r.symm.injective (Subtype.ext e),
    fun i => (mem_filter.mp (r.symm i).property).2,?_,b.some⟩⟩
  intro x hx
  have hx' : x ∈ S := by
    have := G.single hp good x
    simp [S,free] at hx ⊢
    omega
  exact ⟨r ⟨x,hx'⟩,by simp⟩

namespace Layout
variable (L : Layout G p n)

def piece := L.blocks.part
def collect (S : Finset (Fin n)) := S.biUnion L.piece
def e (x y : Fin p) := G.edges (L.pin x) (L.pin y)
def f (x : Fin p) (i : Fin n) := ∑ y ∈ L.piece i, G.edges (L.pin x) y
def size (i : Fin n) := (L.piece i).card

theorem mem (i : Fin n) {x : V} (a : x ∈ L.piece i) : x ∈ G.free :=
  L.blocks.cover.subset (mem_biUnion.mpr ⟨i,mem_univ _,a⟩)

theorem zero (i : Fin n) {x : V} (a : x ∈ L.piece i) : G.ports x = 0 :=
  (mem_filter.mp (L.mem i a)).2

theorem away (i : Fin n) (x : Fin p) : L.pin x ∉ L.piece i := by
  intro h
  have := L.zero _ h
  rw [L.one] at this
  contradiction

theorem outside (S : Finset (Fin n)) (x : Fin p) : L.pin x ∉ L.collect S := by
  intro h
  obtain ⟨i,_,a⟩ := mem_biUnion.mp h
  exact L.away i x a

theorem dis (S : Finset (Fin n)) : (S : Set (Fin n)).PairwiseDisjoint L.piece :=
  fun i _ j _ hij => L.blocks.sep i j hij

theorem sum_all (z : V → ℕ) :
    (∑ x, z x) = (∑ x, z (L.pin x)) + ∑ i, ∑ y ∈ L.piece i, z y := by
  let S := univ.image L.pin
  have dis : Disjoint S G.free := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp [free,L.one] at hy
  have cov : S ∪ G.free = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases u : x ∈ G.free
    · exact mem_union_right _ u
    obtain ⟨i,rfl⟩ := L.full x u
    exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  conv_lhs => rw [← cov,sum_union dis]
  rw [sum_image L.inj.injOn,← sum_biUnion (L.dis _)]
  exact congrArg (_ + ·) (congrArg (fun R => ∑ v ∈ R, z v) L.blocks.cover.symm)

theorem number : p + ∑ i, L.size i = Fintype.card V := by
  simpa [size] using (L.sum_all (fun _ => 1)).symm

theorem sym (x y : Fin p) : L.e x y = L.e y x := G.symm _ _

theorem row (x : Fin p) : (∑ y, L.e x y) + ∑ i, L.f x i = 3 := by
  have h := G.degree (L.pin x)
  rw [L.one,L.sum_all] at h
  unfold e f
  omega

theorem cap (i : Fin n) : (∑ x, L.f x i) ≤ 2 * L.size i + 2 := by
  have a (y : V) (hy : y ∈ L.piece i) :
      (∑ x, G.edges (L.pin x) y) + (∑ z ∈ L.piece i, G.edges y z) ≤ 4 := by
    have h := G.degree y
    rw [L.zero _ hy,zero_add,L.sum_all] at h
    rw [← h,show (∑ x, G.edges (L.pin x) y) = ∑ x, G.edges y (L.pin x) from
      sum_congr rfl fun x _ => G.symm _ _]
    exact Nat.add_le_add le_rfl (single_le_sum (f:=fun j => ∑ z ∈ L.piece j, G.edges y z)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  have b := sum_le_sum a
  rw [sum_add_distrib,sum_comm,sum_const,smul_eq_mul] at b
  have t : 2*(L.piece i).card ≤ G.mass (L.piece i) + 2 := L.blocks.dense i
  unfold mass at t
  unfold size f
  omega
end Layout
end TSP.Parity.PortGraph
