module
public import TSP.Parity.Parts

@[expose] public section
noncomputable section
namespace Routing
open Finset
set_option maxHeartbeats 1500000
variable {V E P I : Type} {k m n g B : ℕ} {G : Board.Shape V E P}
  {T : Board.Signed G k} {r : Pairs k} {F : Star.Formula m n k} {D : Stems m}
  {a : Fin n → Bool} {f : I → Part m n V}

def allowance (n k B m g : ℕ) := n*(k/B) + 8*5^(2*g)*n + 2*m/g

variable [Fintype V]
theorem silent_bound (hb : 0 < B) (thin : ∀ b : Bool, Board.Sparse G (fun e => T.sign e == b) B k)
    (A : Finset I) (ok : ∀ i ∈ A, (f i).Valid D T F a)
    (dis : (A : Set I).Pairwise fun i j => (f i).Apart (f j))
    (empty : ∀ i ∈ A, ¬ ((f i).tips T a).Nonempty) : A.card ≤ n*(k/B) := by
  classical
  let R (x : Fin n) (i : I) := (f i).region x
  let C (x : Fin n) := A.filter fun i => (R x i).Nonempty
  have sub : A ⊆ univ.biUnion C := by
    intro i hi
    obtain ⟨x,v⟩ := (f i).silent (ok i hi) (empty i hi)
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨hi,v⟩⟩
  have u (x : Fin n) (_ : x ∈ univ) : (C x).card ≤ k/B := by
    have sep : (C x : Set I).PairwiseDisjoint (R x) := by
      intro i hi j hj ne
      exact disjoint_left.mpr fun v h t => (dis (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne).2
        x v (mem_filter.mp h).2 (mem_filter.mp t).2
    have inj : Set.InjOn (R x) ↑(C x) := by
      intro i hi j hj eq
      by_contra ne
      have d : Disjoint (R x i) (R x j) := sep hi hj ne
      rw [eq,disjoint_self] at d
      exact (mem_filter.mp hj).2.ne_empty d
    rw [← card_image_of_injOn inj,Nat.le_div_iff_mul_le hb,mul_comm]
    apply thin (a x)
    · intro S hs
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      obtain ⟨w,v⟩ := mem_filter.mp hi
      exact (f i).isolated (ok i w) (empty i w) x v
    intro U hu W hw ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    exact sep hi hj (fun e => ne (congrArg _ e))
  simpa using (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum u))

theorem part_count (hb : 0 < B) (hg : 0 < g)
    (thin : ∀ b : Bool, Board.Sparse G (fun e => T.sign e == b) B k)
    (res : Respects T r) (pack : Packed D r F (2*g))
    (A : Finset I) (ok : ∀ i ∈ A, (f i).Valid D T F a)
    (dis : (A : Set I).Pairwise fun i j => (f i).Apart (f j)) :
    A.card ≤ allowance n k B m g := by
  classical
  let u (i : I) := ((f i).tips T a).Nonempty
  have low := silent_bound (f:=f) (D:=D) (F:=F) (a:=a) hb thin (A.filter fun i => ¬u i)
    (fun i h => ok i (mem_filter.mp h).1)
    (fun _ hi _ hj => dis (mem_filter.mp hi).1 (mem_filter.mp hj).1) (fun _ h => (mem_filter.mp h).2)
  have high := pack I (A.filter u) (fun i => (f i).tips T a) (by
    intro i hi
    obtain ⟨h,t⟩ := mem_filter.mp hi
    exact ⟨t,(f i).closed (ok i h) res,(f i).even (ok i h)⟩)
    (fun _ hi _ hj ne => Part.disjoint _ (dis (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne))
  have le : (A.filter u).card - 8*5^(2*g)*n ≤ 2*m/g := by
    rw [Nat.le_div_iff_mul_le hg,Nat.sub_mul,Nat.sub_le_iff_le_add]
    nlinarith
  have eq := card_filter_add_card_filter_not (s:=A) u
  unfold allowance
  omega

def Limited (D : Stems m) (T : Board.Signed G k) (F : Star.Formula m n k) (S : ℕ) :=
  ∀ a (I : Type) (A : Finset I) (f : I → Part m n V),
    (∀ i ∈ A, (f i).Valid D T F a) →
    (A : Set I).Pairwise (fun i j => (f i).Apart (f j)) → A.card ≤ S

variable [Fintype E] [Fintype P] {d t : ℕ}
/-- One placement suffices for all assignments and disjoint families of pieces. (`lem:routing`) -/
theorem placement (h : Board.Tally G) (T : Board.Signed G (2*((2*t)*d)))
    (hb : 0 < B) (hg : 0 < g)
    (thin : ∀ b : Bool, Board.Sparse G (fun e => T.sign e == b) B (2*((2*t)*d)))
    (A : Star.XOR m n d) :
    ∃ F : Star.Formula (4*(2*t)*m) n (2*((2*t)*d)),
      Aligned F (Star.balanceXOR A (2*t)) ∧ RowsEqual (duplicates m t) F ∧
      (∀ a, Star.violations F a = 4*(2*t)*Star.errors A a) ∧
      Limited (duplicates m t) T F (allowance n (2*((2*t)*d)) B (4*(2*t)*m) g) := by
  obtain ⟨r,res⟩ := pair_ports h T
  obtain ⟨F,same,pack,rows,cost⟩ := routed A t (2*g) r
  exact ⟨F,same,rows,cost,fun _ _ _ _ => part_count hb hg thin res pack _⟩
end Routing
