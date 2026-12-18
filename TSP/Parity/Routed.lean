module
public import TSP.Parity.RoutingGreedy
public import TSP.Parity.Source

@[expose] public section
noncomputable section
namespace Routing
open Finset
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048
variable {m n k : ℕ}

structure Pairs (k : ℕ) where
  other : Star.Port k → Star.Port k
  inv : Function.Involutive other
  ne : ∀ a, other a ≠ a
  polarity : ∀ a, (other a).1 = a.1

structure Stems (m : ℕ) where
  other : Fin m → Fin m
  inv : Function.Involutive other
  ne : ∀ a, other a ≠ a

abbrev Contact (n k : ℕ) := Fin n × Star.Port k
abbrev Tip (m n k : ℕ) := Fin m ⊕ Contact n k

def place (F : Star.Formula m n k) : Tip m n k → Fin m
  | .inl i => i
  | .inr u => (F.symm u).1

def kind : Tip m n k → Option (Fin n × Bool)
  | .inl _ => none
  | .inr u => some (u.1,u.2.1)

def pair (D : Stems m) (T : Pairs k) : Tip m n k → Tip m n k
  | .inl i => .inl (D.other i)
  | .inr u => .inr (u.1,T.other u.2)

def layout (D : Stems m) (T : Pairs k) (F : Star.Formula m n k) :
    Layout (Tip m n k) (Fin m) (Fin n × Bool) where
  row := place F
  kind := kind
  mate := pair D T
  inv := by rintro (i|⟨u,q⟩) <;> simp [pair,D.inv _,T.inv _]
  ne := by rintro (i|⟨u,q⟩) <;> simp [pair,D.ne _,T.ne _]
  same := by rintro (i|⟨u,q⟩) <;> simp [kind,pair,T.polarity]
  fixed := by rintro (i|a) (j|b) <;> simp [kind,place]
  capacity := by
    intro y
    let f : Option Star.I → Tip m n k := fun j => j.elim (.inl y) fun j => .inr (F (y,j))
    apply le_trans (card_le_card (t:=univ.image f) ?_) (le_trans card_image_le (by simp [Star.I]))
    rintro (i|u) h
    · have e : i = y := (mem_filter.mp h).2
      exact mem_image.mpr ⟨none,mem_univ _,by simp [f,e]⟩
    have e : (F.symm u).1 = y := (mem_filter.mp h).2
    exact mem_image.mpr ⟨some (F.symm u).2,mem_univ _,by simp [f,← e]⟩

variable {D : Stems m} {T : Pairs k} {F : Star.Formula m n k}

/-- Permuting positions within classes leaves every signed literal unchanged. -/
theorem permute {r : Equiv.Perm (Tip m n k)} (h : (layout D T F).Legal r) :
    ∃ F' : Star.Formula m n k, place F' = place F ∘ r ∧
      ∀ x, ((F' x).1,(F' x).2.1) = ((F x).1,(F x).2.1) := by
  have t (u : Contact n k) :
      ∃ v, r (.inr u) = Sum.inr v ∧ (v.1,v.2.1) = (u.1,u.2.1) := by
    have a : kind (r (.inr u)) = some (u.1,u.2.1) := h.1 _
    cases k : r (.inr u) with
    | inl i => simp [k,kind] at a
    | inr v => exact ⟨v,rfl,by simpa [k,kind] using a⟩
  choose f eq same using t
  let e : Equiv.Perm (Contact n k) := Equiv.ofBijective f
    (Finite.injective_iff_bijective.mp (by
      intro a b u
      exact Sum.inr.inj (r.injective ((eq a).trans ((congrArg Sum.inr u).trans (eq b).symm)))))
  refine ⟨F.trans e.symm,?_,?_⟩
  · funext t
    cases t with
    | inl i =>
      have u := h.2 (.inl i) rfl
      simp [place,u]
    | inr a =>
      rw [Function.comp_apply,eq]; rfl
  intro x
  have p := same (e.symm (F x))
  rw [show f (e.symm (F x)) = F x from e.apply_symm_apply _] at p
  exact p.symm

def Packed (D : Stems m) (T : Pairs k) (F : Star.Formula m n k) (g : ℕ) :=
  ∀ (I : Type) (P : Finset I) (f : I → Finset (Tip m n k)),
    (∀ i ∈ P, (f i).Nonempty ∧ (layout D T F).Paired (f i) ∧
      Layout.EvenRows (place F) (f i)) →
    (P : Set I).PairwiseDisjoint f →
    g*P.card ≤ 4*m + g*(8*5^g*n)

theorem route (D : Stems m) (T : Pairs k) (F : Star.Formula m n k) (g : ℕ) :
    ∃ F' : Star.Formula m n k, Packed D T F' g ∧
      ∀ x, ((F' x).1,(F' x).2.1) = ((F x).1,(F x).2.1) := by
  obtain ⟨r,A,h,u⟩ := (layout D T F).greedy g
  obtain ⟨F',eq,a⟩ := permute h.legal
  refine ⟨F',?_,a⟩
  intro I P f valid dis
  have e : Fintype.card (Tip m n k) = 4*m := by
    have b := Fintype.card_congr F.symm
    change Fintype.card (Fin m ⊕ (Fin n × Star.Port k)) = _
    rw [Fintype.card_sum,b]
    simp [Star.I]; omega
  have l := Layout.packing h P f (fun i hi => ⟨(valid i hi).1,(valid i hi).2.1,
    show Layout.EvenRows (place F ∘ r) (f i) from eq ▸ (valid i hi).2.2⟩) dis
  rw [e] at l
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at u
  apply l.trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (u.trans_eq (by ring))) _
end Routing
