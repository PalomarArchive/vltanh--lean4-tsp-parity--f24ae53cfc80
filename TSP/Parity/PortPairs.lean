module
public import TSP.Parity.RoutedXor
public import TSP.Parity.Board

@[expose] public section
noncomputable section
namespace Routing
open Finset
set_option maxHeartbeats 1200000
variable {V E P : Type} {k : ℕ} {G : Board.Shape V E P}

theorem fiber_pairs {X Y : Type} [Fintype X] [DecidableEq Y] (f : X → Y)
    (h : ∀ y, Even (Fintype.card {x // f x = y})) :
    ∃ r : X → X, Function.Involutive r ∧ (∀ x, r x ≠ x) ∧ ∀ x, f (r x) = f x := by
  choose t ht using h
  let e (y : Y) : {x // f x = y} ≃ Fin (2*t y) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,two_mul,ht])
  let u : (Σ y, {x // f x = y}) → (Σ y, {x // f x = y}) :=
    fun a => ⟨a.1,(e a.1).symm (switch (t a.1) (e a.1 a.2))⟩
  let s := Equiv.sigmaFiberEquiv f
  refine ⟨fun x => s (u (s.symm x)),?_,?_,?_⟩
  · intro x
    obtain ⟨⟨y,a⟩,rfl⟩ := s.surjective x
    simp [u,switch_twice _ _]
  · intro x
    obtain ⟨⟨y,a⟩,rfl⟩ := s.surjective x
    simp [u,Equiv.symm_apply_eq,switch_ne]
  intro x
  obtain ⟨⟨y,a⟩,rfl⟩ := s.surjective x
  simp only [Equiv.symm_apply_apply]
  exact (u ⟨y,a⟩).2.property.trans a.property.symm

def Constant (T : Board.Signed G k) (b : Bool) (z : V → Bool) :=
  ∀ e, T.sign (.inl e) = b → z (G.left e) = z (G.right e)

def Respects (T : Board.Signed G k) (r : Pairs k) :=
  ∀ (p : Star.Port k) (z : V → Bool), Constant T p.1 z →
    z (G.port (T.slots p)) = z (G.port (T.slots (r.other p)))

open scoped Classical in
def signature (T : Board.Signed G k) (b : Bool) (v : V) : (V → Bool) → Bool :=
  fun z => if Constant T b z then z v else false

def key (T : Board.Signed G k) (p : Star.Port k) :=
  (p.1, signature T p.1 (G.port (T.slots p)))

variable [Fintype V] [Fintype E] [Fintype P]

theorem pair_ports (t : Board.Tally G) (T : Board.Signed G k) :
    ∃ r, Respects T r := by
  classical
  have fibers (y : Bool × ((V → Bool) → Bool)) : Even (Fintype.card {p // key T p = y}) := by
    rcases y with ⟨b,w⟩
    let f (e : E ⊕ P) := (T.sign e == b).toNat
    let z (v : V) : ℕ := if signature T b v = w then 1 else 0
    have h : Even (∑ v, G.load f v * z v) :=
      even_sum _ fun v _ => by rw [show G.load f v = 2 from T.balanced b v]; exact even_two.mul_right _
    have g : Even (∑ e, f (.inl e)*(z (G.left e) + z (G.right e))) := by
      apply even_sum
      intro e _
      by_cases a : T.sign (.inl e) = b
      · have eq : signature T b (G.left e) = signature T b (G.right e) := by
          funext x
          by_cases c : Constant T b x
          · simp [signature,c,c e a]
          simp [signature,c]
        simp only [z,eq]
        exact Even.mul_left ⟨_,rfl⟩ _
      simp [f,beq_eq_false_iff_ne.mpr a]
    rw [t,Nat.even_add] at h
    have u := h.mp g
    rw [← Equiv.sum_comp T.slots] at u
    rw [Fintype.card_subtype,← Nat.cast_id (filter _ _).card,← sum_boole]
    convert u using 1
    apply sum_congr rfl
    intro p _
    by_cases a : p.1 = b
    · simp [f,z,key,T.polarity,a]
    simp [f,key,T.polarity,a,beq_eq_false_iff_ne.mpr a]
  obtain ⟨r,inv,ne,e⟩ := fiber_pairs (key T) fibers
  have pol (p) : (r p).1 = p.1 := (Prod.mk.inj (e p)).1
  refine ⟨⟨r,inv,ne,pol⟩,?_⟩
  intro p z c
  have h := congrFun (congrArg Prod.snd (e p)) z
  simp only [key,signature,pol,↓reduceIte, c] at h
  exact h.symm
end Routing
