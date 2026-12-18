module
public import Parity.Signing

@[expose] public section
noncomputable section
namespace Star
open Finset
set_option maxHeartbeats 1800000
variable {k n m : ℕ}

/-- Ports are indexed by bank and center. A balanced formula bijectively
    numbers the k occurrences of each variable with each polarity.
    Literal (x,p) is true iff the value of x equals p. -/
abbrev Port (k : ℕ) := Bool × Fin k
abbrev Formula (m n k : ℕ) := (Fin m × I) ≃ (Fin n × Port k)
abbrev Label (k : ℕ) := Bool → Side k
def atPort (a : Label k) (q : Port k) : Bool := (a q.1).port q.2
def Coherent (π : Pairing k) (a : Label k) := agrees π (a true).stub (a false).stub
def Mixed (a : Label k) := M (a true) + M (a false)

structure Template (k : ℕ) where
  π : Pairing k
  signs : Label k
  slots : Equiv.Perm (Port k)
  common : Coherent π signs
  balanced : ∀ b, Balanced (signs b)
  polarity : ∀ q, atPort signs (slots q) = q.1

def lit (F : Formula m n k) (v : Fin n → Bool) (p : Fin m × I) : Bool :=
  decide (v (F p).1 = (F p).2.1)
def bad (t : Triple) : ℕ := if count3 t % 2 = 0 then 1 else 0
def score (z : Fin m × I → Bool) := ∑ i, bad (fun j => z (i,j))
def violations (F : Formula m n k) (v : Fin n → Bool) := score (lit F v)

def singles (T : Template k) (F : Formula m n k) (a : Fin n → Label k)
    (p : Fin m × I) : Bool :=
  decide (atPort (a (F p).1) (T.slots (F p).2) = (F p).2.1)

def paintAll (v : Bool) : Label k :=
  fun _ => ⟨fun _ => v,fun _ _ => v,fun _ _ _ => v⟩
def majority (a : Label k) : Bool := decide (k < D (a true) + D (a false))

private theorem half_card (s : Label k) (h : ∀ b, Balanced (s b)) (b : Bool) :
    Fintype.card {q : Port k // atPort s q = b} = k := by
  have aux (a : Side k) (ha : Balanced a) :
      2*(∑ i, if a.port i = b then 1 else 0 : ℕ) = k := by
    have hk := ha.2.2
    have e := (flip_counts a).2.1
    cases b
    · have eq : (∑ i, if a.port i = false then 1 else 0 : ℕ) = D (flip a) := by
        apply sum_congr rfl
        intro i _
        simp only [flip]
        cases a.port i <;> rfl
      omega
    · have eq : (∑ i, if a.port i = true then 1 else 0 : ℕ) = D a := by
        apply sum_congr rfl
        intro i _
        cases a.port i <;> simp
      omega
  rw [Fintype.card_subtype, ← Nat.cast_id (filter _ _).card, ← sum_boole,
      Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [atPort]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [Nat.mul_add, two_mul k]
  exact congrArg₂ Nat.add (aux _ (h true)) (aux _ (h false))

theorem assign_slots (s : Label k) (h : ∀ b, Balanced (s b)) :
    ∃ r : Equiv.Perm (Port k), ∀ q, atPort s (r q) = q.1 := by
  let e (b : Bool) : Fin k ≃ {q : Port k // atPort s q = b} :=
    Fintype.equivOfCardEq (by rw [half_card s h,Fintype.card_fin])
  let f (q : Port k) : Port k := (e q.1 q.2).val
  have key (q : Port k) : atPort s (f q) = q.1 := (e q.1 q.2).property
  have inj : Function.Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h0
    have bc : b = c := (key (b,i)).symm.trans ((congrArg _ h0).trans (key (c,j)))
    subst c
    have ij := (e b).injective (show e b i = e b j from Subtype.ext h0)
    rw [ij]
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,key⟩

theorem signed_existence (B : ℕ) : ∃ K : ℕ, ∀ l ≥ K, ∃ T : Template (2*l),
    Good T.π ∧ Connected T.π ∧ Sparse T.π B := by
  obtain ⟨K,h⟩ := existence B
  refine ⟨K,fun l hl => ?_⟩
  obtain ⟨π,hπ,hc,hs⟩ := h (2*l) (by omega)
  obtain ⟨a,b,hab,ba,bb⟩ := sign π
  let s : Label (2*l) := fun i => if i then a else b
  have bal : ∀ i, Balanced (s i) := by intro i; cases i; exact bb; exact ba
  obtain ⟨r,hr⟩ := assign_slots s bal
  exact ⟨⟨π,s,r,hab,bal,hr⟩,hπ,hc,hs⟩

def changeBit (x y : Bool) : ℕ := if x = y then 0 else 1

theorem round_one {π : Pairing k} (h : Good π) (a : Label k) (co : Coherent π a) :
    (∑ q, changeBit (majority a) (atPort a q)) ≤ Mixed a := by
  have ht := (flip_counts (a true)).2.1
  have hf := (flip_counts (a false)).2.1
  have u := h _ _ co
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  unfold Mixed atPort
  have x (z : Side k) : (∑ i, changeBit false (z.port i)) = D z := by
    unfold D; apply sum_congr rfl; intro i _; cases z.port i <;> rfl
  have y (z : Side k) : (∑ i, changeBit true (z.port i)) = D (flip z) := by
    simp only [D,flip]; apply sum_congr rfl; intro i _; cases z.port i <;> rfl
  by_cases t : k < D (a true) + D (a false)
  · simp only [majority,decide_eq_true t,y]; omega
  · simp only [majority,decide_eq_false t,x]; omega

theorem score_change (a b : Fin m × I → Bool) :
    score a ≤ score b + ∑ p, changeBit (a p) (b p) := by
  have h : ∀ u v : Triple, bad u ≤ bad v + ∑ j, changeBit (u j) (v j) := by decide +kernel
  rw [score,score,Fintype.sum_prod_type,← sum_add_distrib]
  exact sum_le_sum fun i _ => h (fun j => a (i,j)) (fun j => b (i,j))

theorem decode {T : Template k} (h : Good T.π) (F : Formula m n k)
    (a : Fin n → Label k) (co : ∀ x, Coherent T.π (a x)) :
    violations F (fun x => majority (a x)) ≤ score (singles T F a) + ∑ x, Mixed (a x) := by
  apply le_trans (score_change _ _)
  apply Nat.add_le_add_left
  let g (p : Fin n × Port k) := changeBit (majority (a p.1)) (atPort (a p.1) (T.slots p.2))
  have t : ∀ x y b : Bool, changeBit (decide (x = b)) (decide (y = b)) = changeBit x y :=
    by decide +kernel
  simp only [lit,singles,t]
  change (∑ p, g (F p)) ≤ _
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  change (∑ q, changeBit (majority (a i)) (atPort (a i) (T.slots q))) ≤ _
  rw [Equiv.sum_comp T.slots (fun q => changeBit (majority (a i)) (atPort (a i) q))]
  exact round_one h _ (co i)

theorem size (F : Formula m n k) : 3*m = 2*k*n := by
  have h := Fintype.card_congr F
  simp only [Fintype.card_prod,Fintype.card_fin,I,Port,Fintype.card_bool] at h
  rw [Nat.mul_comm m, Nat.mul_comm n] at h
  exact h

end Star
