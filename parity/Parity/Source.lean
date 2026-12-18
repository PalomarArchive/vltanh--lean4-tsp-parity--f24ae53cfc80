module
public import Parity.Gap

@[expose] public section
noncomputable section
namespace Star
open Finset
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1024
variable {m n D t : ℕ}

/-- A labelled occurrence bijection and one target bit per row. -/
structure XOR (m n D : ℕ) where
  occ : (Fin m × I) ≃ (Fin n × Fin D)
  rhs : Fin m → Bool

def miss (b : Bool) (u : Triple) : ℕ := if count3 u % 2 = b.toNat then 0 else 1
def errors (A : XOR m n D) (d : Fin n → Bool) :=
  ∑ i, miss (A.rhs i) (fun j => d (A.occ (i,j)).1)

abbrev Copies (m t : ℕ) := Fin m × Fin t × Bool × Bool
def locate (m t : ℕ) : Fin (4*t*m) ≃ Copies m t :=
  Fintype.equivOfCardEq (by simp [Copies]; ring)
def locateSlot (D t : ℕ) : Fin D × Fin t × Bool ≃ Fin (2*(t*D)) :=
  Fintype.equivOfCardEq (by simp;ring)

def pattern (b x y : Bool) (j : I) :=
  if j = 0 then x else if j = 1 then y else b ^^ x ^^ y
def leftOver (x y : Bool) (j : I) := if j = 0 then y else x

theorem patterns : ∀ (b x y z w : Bool) (j : I),
    pattern b x y j = pattern b z w j → leftOver x y j = leftOver z w j →
    x = z ∧ y = w := by decide +kernel

theorem same_score : ∀ (b x y : Bool) (u : Triple),
    bad (fun j => decide (u j = pattern b x y j)) = miss b u := by decide +kernel

def wire (A : XOR m n D) (t : ℕ) (p : Fin (4*t*m) × I) :
    Fin n × Port (2*(t*D)) :=
  let q := locate m t p.1
  let x := A.occ (q.1,p.2)
  (x.1,pattern (A.rhs q.1) q.2.2.1 q.2.2.2 p.2,
    locateSlot D t (x.2,q.2.1,leftOver q.2.2.1 q.2.2.2 p.2))

theorem wire_injective (A : XOR m n D) (t : ℕ) : Function.Injective (wire A t) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ h
  simp only [wire,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  obtain ⟨e1,hp,e2,et,ho⟩ := h
  obtain ⟨ef,rfl⟩ := Prod.mk.inj (A.occ.injective (Prod.ext e1 e2))
  rw [ef] at hp
  obtain ⟨a,b⟩ := patterns _ _ _ _ _ _ hp ho
  exact Prod.ext ((locate m t).injective (Prod.ext ef (Prod.ext et (Prod.ext a b)))) rfl

def balanceXOR (A : XOR m n D) (t : ℕ) : Formula (4*t*m) n (2*(t*D)) :=
  Equiv.ofBijective (wire A t) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨wire_injective A t,by
    have h := Fintype.card_congr A.occ
    simp only [I,Port,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at *
    nlinarith [congrArg (fun z => 4*t*z) h]⟩)

theorem score_balance (A : XOR m n D) (t : ℕ) (d : Fin n → Bool) :
    violations (balanceXOR A t) d = 4*t*errors A d := by
  let f (q : Copies m t) := miss (A.rhs q.1) (fun j => d (A.occ (q.1,j)).1)
  have eq : violations (balanceXOR A t) d = ∑ i, f (locate m t i) := by
    unfold violations score
    apply sum_congr rfl
    intro i _
    exact same_score (A.rhs (locate m t i).1) (locate m t i).2.2.1 (locate m t i).2.2.2
      (fun j => d (A.occ ((locate m t i).1,j)).1)
  rw [eq,Equiv.sum_comp,Fintype.sum_prod_type,errors,mul_sum]
  apply sum_congr rfl;intro i _
  simp only [f,Fintype.card_prod,Fintype.card_bool,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]
  ring

theorem source_gap (p q : ℕ) (hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    ∃ r : ℕ, 3 ≤ r ∧ p*(80*r+8) + 108*q < q*(81*r) ∧
    ∀ D : ℕ, 0 < D → ∃ t : ℕ, 0 < t ∧ ∃ T : Template (2*(t*D)),
    ∀ {m n : ℕ} (A : XOR m n D),
      (∀ d, violations (balanceXOR A t) d = 4*t*errors A d) ∧
      ((∃ d, r*errors A d ≤ m) → ∃ w : Flow n (4*t*m) (2*(t*D)) r,
        EvenFlow T (balanceXOR A t) w ∧ Spanning T (balanceXOR A t) w ∧
        networkCost T (balanceXOR A t) w ≤ (80*r+8)*(4*t*m)) ∧
      ((∀ d, r*m ≤ 2*r*errors A d + 2*m) → ∀ w : Flow n (4*t*m) (2*(t*D)) r,
        EvenFlow T (balanceXOR A t) w → Spanning T (balanceXOR A t) w →
        81*r*(4*t*m) ≤ networkCost T (balanceXOR A t) w + 108*(4*t*m)) := by
  obtain ⟨r,hr,sep,K,h⟩ := network_gap p q hp hq ratio
  refine ⟨r,hr,sep,fun D hd => ?_⟩
  let t := K+1
  have tpos : 0 < t := by unfold t; omega
  obtain ⟨T,_,_,_,_,gap⟩ := h (t*D) (le_trans (by unfold t;omega) (Nat.le_mul_of_pos_right t hd))
  refine ⟨t,tpos,T,?_⟩
  intro m n A
  refine ⟨score_balance A t,?_,?_⟩
  · rintro ⟨d,y⟩
    apply (gap (balanceXOR A t)).1
    refine ⟨d,?_⟩
    rw [score_balance,mul_left_comm r (4*t)]
    exact Nat.mul_le_mul_left _ y
  · intro no
    apply (gap (balanceXOR A t)).2
    intro d
    rw [score_balance,mul_left_comm r (4*t),mul_left_comm (2*r) (4*t),
      mul_left_comm 2 (4*t),← mul_add]
    exact Nat.mul_le_mul_left _ (no d)
end Star
