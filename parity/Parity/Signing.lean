module
public import Parity.Existence
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section
noncomputable section
namespace Star
open Finset
set_option maxHeartbeats 1800000
variable {l k : ℕ}

/-- The pairs on each side form the two parts of a bipartite multigraph.
    Hall selects exactly one of the two edges at every vertex, even in
    the presence of parallel edges. -/
theorem halving {X : Type} [Fintype X] (p : Equiv.Perm (X × Bool)) :
    ∃ a b : X × Bool → Bool, (∀ x, a x = b (p x)) ∧
      (∀ i, a (i,false) ≠ a (i,true)) ∧ (∀ i, b (i,false) ≠ b (i,true)) := by
  classical
  let t (x : X) := univ.image fun i : Bool => (p (x,i)).1
  have hall (s : Finset X) : s.card ≤ (s.biUnion t).card := by
    have w : (s ×ˢ univ).image p ⊆ (s.biUnion t) ×ˢ univ := by
      intro x hx
      obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hx
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨u,(mem_product.mp h).1,
        mem_image.mpr ⟨v,mem_univ _,rfl⟩⟩,mem_univ _⟩
    have hw := card_le_card w
    rw [card_image_of_injective _ p.injective,card_product,card_product,card_univ,
      Fintype.card_bool] at hw
    omega
  obtain ⟨f,hf,m⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have pick (x : X) : ∃ i : Bool, (p (x,i)).1 = f x := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (m x)
    exact ⟨i,hi⟩
  choose u hu using pick
  let a (x : X × Bool) := decide (x.2 = u x.1)
  refine ⟨a,a ∘ p.symm,fun x => by simp,?_,?_⟩
  · intro i
    simp only [a]
    cases u i <;> simp
  intro i
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective hf i
  have key (z : Bool) : a (p.symm (f j,z)) = true ↔ z = (p (j,u j)).2 := by
    constructor
    · let q := p.symm (f j,z)
      have h : p q = (f j,z) := p.apply_symm_apply _
      intro e
      have ueq : q.2 = u q.1 := of_decide_eq_true e
      have e1 : q.1 = j := hf ((hu q.1).symm.trans (by rw [← ueq]; exact congrArg Prod.fst h))
      have eq : q = (j,u j) := Prod.ext e1 (ueq.trans (congrArg u e1))
      exact congrArg Prod.snd (h.symm.trans (congrArg p eq))
    · intro e
      rw [e,← hu j, Prod.mk.eta, p.symm_apply_apply]
      simp [a]
  simp only [Function.comp_apply]
  have a0 := key false
  have a1 := key true
  cases h : (p (j,u j)).2 <;> simp [h] at a0 a1 <;> simp [a0,a1]

abbrev Group (l : ℕ) := (Fin (2*l) × I) ⊕ Fin (2*l) ⊕ Fin l
def dual (l : ℕ) : (Fin l × Bool) ≃ Fin (2*l) :=
  Fintype.equivOfCardEq (by simp [Nat.mul_comm])

def socket : Group l × Bool → Stub (2*l)
  | (.inl (i,j), b) => (i,j,if b then 2 else 1)
  | (.inr (.inl i), b) => (i,if b then 1 else 0,0)
  | (.inr (.inr i), b) => (dual l (i,b),2,0)

def numbering (l : ℕ) : Group l × Bool ≃ Stub (2*l) :=
  Equiv.ofBijective socket ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    rintro ⟨⟨⟨i,j⟩⟩|⟨i⟩|⟨i⟩,a⟩ ⟨⟨⟨u,v⟩⟩|⟨u⟩|⟨u⟩,b⟩
    all_goals cases a <;> cases b <;> simp [socket], by simp [Group,Stub,I]; omega⟩)

/-- Each leaf pairs its last two sockets, and its first socket has sign
    opposite its spoke. The first two spokes are paired at the center.
    The port is opposite the last spoke. -/
def paint (s : Bank k) : Side k :=
  ⟨fun i => s i 2 0, fun i j => !(s i j 0), s⟩

def Balanced (a : Side k) :=
  (∀ i, (a.port i).toNat + count3 (a.spoke i) = 2) ∧
  (∀ i j, (a.spoke i j).toNat + count3 (a.stub i j) = 2) ∧
  2 * D a = k

def dye (x : Group l × Bool → Bool) : Bank (2*l) :=
  fun i j r => x ((numbering l).symm (i,j,r))

theorem balance {x : Group l × Bool → Bool} (hx : ∀ i, x (i,false) ≠ x (i,true)) :
    Balanced (paint (dye x)) := by
  have one (i : Group l) :
      (readBit (dye x) (socket (i,false))).toNat +
      (readBit (dye x) (socket (i,true))).toNat = 1 := by
    change (x ((numbering l).symm (numbering l (i,false)))).toNat +
      (x ((numbering l).symm (numbering l (i,true)))).toNat = 1
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have := hx i
    cases h : x (i,false) <;> cases g : x (i,true) <;> simp_all only [Bool.toNat_true,
      Bool.toNat_false,zero_add,add_zero,ne_eq,not_true_eq_false]
  have inv (b : Bool) : (!b).toNat + b.toNat = 1 := by cases b <;> decide
  refine ⟨?_,?_,?_⟩
  · intro i
    have h := one (.inr (.inl i))
    simp only [socket, readBit, Bool.false_eq_true, ↓reduceIte] at h
    simp only [paint,count3]
    have := inv (dye x i 0 0)
    have := inv (dye x i 1 0)
    have := inv (dye x i 2 0)
    omega
  · intro i j
    have h := one (.inl (i,j))
    simp only [socket, readBit, Bool.false_eq_true, ↓reduceIte] at h
    simp only [paint,count3]
    have := inv (dye x i j 0)
    omega
  · have t : D (paint (dye x)) = l := by
      unfold D
      rw [← Equiv.sum_comp (dual l), Fintype.sum_prod_type]
      calc
        _ = ∑ _i : Fin l, 1 := by
          apply sum_congr rfl
          intro i _
          rw [Fintype.sum_bool, add_comm]
          exact one (.inr (.inr i))
        _ = l := by simp
    rw [t]

theorem sign (π : Pairing (2*l)) :
    ∃ a b : Side (2*l), agrees π a.stub b.stub ∧ Balanced a ∧ Balanced b := by
  let r := numbering l
  obtain ⟨x,y,h,hx,hy⟩ := halving ((r.trans π).trans r.symm)
  refine ⟨paint (dye x),paint (dye y),?_,balance hx,balance hy⟩
  intro e
  change x (r.symm e) = y (r.symm (π e))
  rw [h]
  simp

end Star
