module
public import TSP.Parity.Board

@[expose] public section
noncomputable section
namespace Dense.Tree
open Finset
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 2048
variable {k : ℕ}

theorem arm_card (k : ℕ) : Fintype.card (Arm k) = 2842*k := by
  have h := Bill.port_card k
  rw [Fintype.card_prod, Fintype.card_bool] at h
  unfold Arm
  omega

theorem vertex_card (k : ℕ) : Fintype.card (Vertex k) = 18614*k := by
  simp only [Vertex, Hub, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum,
    Fintype.card_fin, arm_card]
  omega

/-- Pair the first sockets across the two leaves of each arm and the
remaining sockets within each leaf. -/
def pairPin (i : Fin 3 × Bool) : Bool × Fin 3 :=
  if i.1 = 0 then (i.2,0) else (decide (i.1 = 2),if i.2 then 2 else 1)

def pairs : (Fin 3 × Bool) ≃ (Bool × Fin 3) :=
  Equiv.ofBijective pairPin ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro x y; exact (show ∀ x y, pairPin x = pairPin y → x = y by decide +kernel) _ _, by simp⟩)

def numbered (k : ℕ) : ((Arm k × Fin 3) × Bool) ≃ Stub k :=
  Equiv.trans {
    toFun := fun ⟨⟨a,i⟩,b⟩ => ⟨a.1,a.2,pairs (i,b)⟩
    invFun := fun ⟨i,j,r⟩ => ((⟨i,j⟩,(pairs.symm r).1),(pairs.symm r).2)
    left_inv := by rintro ⟨⟨⟨i,j⟩,u⟩,b⟩; simp
    right_inv := by rintro ⟨i,j,r⟩; simp
  } (position k)

def localSign (a : Arm k) := match a.1.2 with
  | .inl _ => decide (a.2.val < 2)
  | .inr _ => decide (a.2.val % 3 = 0)

def paint (π : Pairing k) (x : Stub k → Bool) : Link k → Bool
  | .inl (.inl i) => x i
  | .inl (.inr (b,.inl (a,j))) =>
    let s := position k ⟨a.1,a.2,j,0⟩
    !(x (if b then s else π.symm s))
  | .inl (.inr (b,.inr (.inl a))) => b == localSign a
  | .inl (.inr (b,.inr (.inr _))) => b
  | .inr (b,a) => !(b == localSign a)

def slots (k : ℕ) : Star.Port (2842*k) ≃ Bill.Port k :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (arm_card k)).symm).trans
    { toFun := fun p => (p.1 ^^ localSign p.2,p.2)
      invFun := fun p => (p.1 ^^ localSign p.2,p.2)
      left_inv := by rintro ⟨b,a⟩; simp
      right_inv := by rintro ⟨b,a⟩; simp }

private theorem fixedHubs :
    (∀ b d : Bool, (∑ j : Fin 4, ((b == decide (j.val < 2)) == d).toNat) = 2) ∧
    ∀ b d t : Bool, (b == d).toNat +
      (∑ j : Fin 3, ((b == decide ((if t then j.val+3 else j.val) % 3 = 0)) == d).toNat) = 2 := by
  decide +kernel

theorem signing (π : Pairing k) : Nonempty (Board.Signed (shape π) (2842*k)) := by
  let r := numbered k
  obtain ⟨u,v,h,hu,hv⟩ := Star.halving ((r.trans π).trans r.symm)
  let x := fun s => u (r.symm s)
  let s := paint π x
  have pair (b : Bool) (a : Arm k) (i : Fin 3) :
      let f (j : Bool) := s (pin π b a (pairs (i,j)).1 (pairs (i,j)).2)
      f false ≠ f true := by
    have val (j : Bool) :
        s (pin π b a (pairs (i,j)).1 (pairs (i,j)).2) =
          if b then u ((a,i),j) else v ((a,i),j) := by
      change u (r.symm (if b then r ((a,i),j) else π.symm (r ((a,i),j)))) = _
      cases b
      · rw [h]; simp
      · simp
    dsimp only
    rw [val,val]
    cases b
    · exact hv _
    · exact hu _
  have opp (p q d : Bool) (h : p ≠ q) : (p == d).toNat + (q == d).toNat = 1 := by
    cases p <;> cases q <;> cases d <;> first | rfl | contradiction
  refine ⟨s,slots k,?_,?_⟩
  · rintro ⟨b,i⟩
    change (!( (b ^^ localSign _) == localSign _)) = b
    exact (show ∀ c : Bool, (!((b ^^ c) == c)) = b by cases b <;> decide) _
  intro d v
  rcases v with ⟨b,⟨a,j⟩|a|⟨g,i|⟨i,t⟩⟩⟩
  · have one : s (pin π b a j 1) ≠ s (pin π b a j 2) := by
      cases j
      · exact pair b a 1
      · exact pair b a 2
    have two : s (twig b a j) ≠ s (pin π b a j 0) := (Bool.not_eq_self _).mp
    change (s (twig b a j) == d).toNat + ∑ i, (s (pin π b a j i) == d).toNat = 2
    rw [Fin.sum_univ_three]
    have := opp _ _ d one
    have := opp _ _ d two
    omega
  · have one : s (.inr (b,a)) ≠ s (branch b a) := (Bool.not_eq_self _).mp
    have two : s (twig b a false) ≠ s (twig b a true) := by
      have e : s (pin π b a false 0) ≠ s (pin π b a true 0) := pair b a 0
      exact (show ∀ u v : Bool, u ≠ v → (!u) ≠ (!v) by decide) _ _ e
    change (s (.inr (b,a)) == d).toNat + (s (branch b a) == d).toNat +
      ∑ j, (s (twig b a j) == d).toNat = 2
    rw [Fintype.sum_bool]
    have := opp _ _ d one
    have := opp _ _ d two
    omega
  · exact fixedHubs.1 b d
  · cases t
    · exact fixedHubs.2 b d false
    · exact fixedHubs.2 b d true
end Dense.Tree
