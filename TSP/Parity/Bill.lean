module
public import TSP.Parity.Mixture
public import TSP.Parity.Source

@[expose] public section
noncomputable section
open Finset
namespace Dense.Bill
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2048

variable {k h M m n a D : ℕ} {π : Pairing k}

/-- An actual port is specified by its bank, group, block and arm. -/
abbrev Port (k : ℕ) := Bool × (Σ i : Index k, Fin (arms i.2))

structure Label (π : Pairing k) where
  bank : Bool → Bank k
  mask : Bool → Masks k
  valid : agrees π (bank true) (bank false)

def totals (s : Block.Bits h) (e : List ℕ) := List.zipWith Nat.add (Block.counts s) e

def bit (s : Block.Bits h) (e : List ℕ) (j : Fin h) :=
  decide ((totals s e).getD j.val 0 % 2 = 1)

def read (w : Label π) (u : Port k) :=
  bit (unpack k (w.bank u.1) u.2.1) (w.mask u.1 u.2.1).val u.2.2

def charge (w : Label π) :=
  mixed (w.bank true) (w.mask true) + mixed (w.bank false) (w.mask false)

def majority (w : Label π) := decide (2842*k < ∑ u, (read w u).toNat)

def selected (F : Star.Formula M n a) (W : Star.Port a ≃ Port k) (w : Fin n → Label π)
    (p : Fin M × Star.I) := decide (read (w (F p).1) (W (F p).2) = (F p).2.1)

def base (k n M : ℕ) := 6 * (18614*k*n) + 8*M

/-- Charge each mixed vertex and each failed raw row in half-units. -/
def cost (F : Star.Formula M n a) (W : Star.Port a ≃ Port k) (w : Fin n → Label π) :=
  base k n M + 2 * ((∑ x, charge (w x)) + Star.score (selected F W w))

theorem port_card (k : ℕ) : Fintype.card (Port k) = 5684*k := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [arms]
  ring

theorem bit_count (hh : h = 4 ∨ h = 6) (s : Block.Bits h) {e : List ℕ}
    (he : e ∈ Block.masks h) : (∑ j, (bit s e j).toNat) = Block.ports s e := by
  have hm : ∀ u ∈ Block.masks h, u.length = h := by
    rcases hh with rfl | rfl <;> decide +kernel
  have len : (totals s e).length = h := by simp [totals, Block.counts, hm e he]
  have eq : List.ofFn (fun j => (bit s e j).toNat) = (totals s e).map (· % 2) := by
    apply List.ext_getElem (by simp [len])
    intro i hi hj
    have p : i < (totals s e).length := by simpa using hj
    simp only [List.getElem_ofFn, List.getElem_map, bit, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem p, Option.getD_some]
    rcases Nat.mod_two_eq_zero_or_one ((totals s e)[i]) with e | e <;> simp [e]
  rw [← List.sum_ofFn, eq]
  rfl

theorem read_count (w : Label π) :
    (∑ u, (read w u).toNat) =
      ports (w.bank true) (w.mask true) + ports (w.bank false) (w.mask false) := by
  have one (b : Bool) : (∑ z, (read w (b,z)).toNat) = ports (w.bank b) (w.mask b) := by
    rw [Fintype.sum_sigma, ports]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact bit_count (arm_size i.2) (unpack k (w.bank b) i) (w.mask b i).property
  rw [Fintype.sum_prod_type, Fintype.sum_bool, one, one]

theorem changes (good : Good π) (w : Label π) :
    (∑ u, Star.changeBit (majority w) (read w u)) ≤ charge w := by
  have t := good _ _ w.valid (w.mask true) (w.mask false)
  dsimp only at t
  rw [← read_count w] at t
  have z (b : Bool) : Star.changeBit false b = b.toNat := by cases b <;> rfl
  have o (b : Bool) : Star.changeBit true b + b.toNat = 1 := by cases b <;> rfl
  unfold charge majority
  by_cases h : 2842*k < ∑ u, (read w u).toNat
  · have e := sum_congr (s₁ := univ) rfl (fun u _ => o (read w u))
    rw [sum_add_distrib, sum_const, card_univ, port_card, smul_eq_mul, mul_one] at e
    rw [decide_eq_true h]
    omega
  simp only [decide_eq_false h, z]
  omega

theorem decode (good : Good π) (F : Star.Formula M n a) (W : Star.Port a ≃ Port k)
    (w : Fin n → Label π) :
    base k n M + 2 * Star.violations F (fun x => majority (w x)) ≤ cost F W w := by
  unfold cost
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply (Star.score_change _ _).trans
  rw [add_comm (∑ x, charge (w x))]
  apply Nat.add_le_add_left
  let g (p : Fin n × Star.Port a) := Star.changeBit (majority (w p.1)) (read (w p.1) (W p.2))
  have t : ∀ x y b : Bool, Star.changeBit (decide (x = b)) (decide (y = b)) =
      Star.changeBit x y := by decide +kernel
  simp only [Star.lit, selected, t]
  change (∑ p, g (F p)) ≤ _
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  change (∑ q, Star.changeBit (majority (w i)) (read (w i) (W q))) ≤ _
  rw [Equiv.sum_comp W (fun q => Star.changeBit (majority (w i)) (read (w i) q))]
  exact changes good _

def constant (π : Pairing k) (b : Bool) : Label π where
  bank _ _ := b
  mask _ i := ⟨List.replicate (arms i.2) b.toNat, by
    have t : ∀ u : Bool, List.replicate (arms i.2) u.toNat ∈ Block.masks (arms i.2) := by
      cases i.2 <;> simp only [arms, Sum.elim_inl, Sum.elim_inr] <;> decide
    exact t b⟩
  valid _ := rfl

theorem constant_block (hh : h = 4 ∨ h = 6) (b : Bool) :
    let s : Block.Bits h := fun _ _ _ => b
    let e := List.replicate h b.toNat
    Block.mixed s e = 0 ∧ ∀ j, bit s e j = b := by
  rcases hh with rfl | rfl <;> cases b <;> decide +kernel

theorem charge_constant (π : Pairing k) (b : Bool) : charge (constant π b) = 0 := by
  have side (a : Bool) : mixed ((constant π b).bank a) ((constant π b).mask a) = 0 :=
    sum_eq_zero fun i _ => (constant_block (arm_size i.2) b).1
  rw [charge, side, side]

theorem read_constant (π : Pairing k) (b : Bool) (u : Port k) : read (constant π b) u = b :=
  (constant_block (arm_size u.2.1.2) b).2 u.2.2

theorem encode (π : Pairing k) (F : Star.Formula M n a) (W : Star.Port a ≃ Port k)
    (d : Fin n → Bool) :
    cost F W (fun x => constant π (d x)) = base k n M + 2 * Star.violations F d := by
  have e : selected F W (fun x => constant π (d x)) = Star.lit F d := by
    funext p
    simp [selected, read_constant, Star.lit]
  simp [cost, charge_constant, e, Star.violations]

theorem base_eq (e : a = 2842*k) (F : Star.Formula M n a) :
    1421 * base k n M = 95131*M := by
  have h := Star.size F
  rw [e] at h
  unfold base
  nlinarith only [h]

/-- Exact assignment costs, majority lower bound and the promise test for a fixed wiring. -/
def Gap (p q r t : ℕ) (π : Pairing k) (A : Star.XOR m n D)
    (W : Star.Port (2*(t*D)) ≃ Port k) : Prop :=
  let F := Star.balanceXOR A t
  let M := 4*t*m
  let C (w : Fin n → Label π) := cost F W w
  (∀ d, C (fun x => constant π (d x)) = base k n M + 2*(4*t*Star.errors A d)) ∧
  (∀ w, base k n M + 2*(4*t*Star.errors A (fun x => majority (w x))) ≤ C w) ∧
  ((∃ d, r*Star.errors A d ≤ m) → ∃ w, 1421*r*C w ≤ (95131*r+2842)*M) ∧
  ((∀ d, r*m ≤ 2*r*Star.errors A d + 2*m) → ∀ w, 96552*r*M ≤ 1421*r*C w + 2842*M) ∧
  (0 < M → ∀ w, (∀ u, q*C w ≤ p*C u) →
    ((∃ d, r*Star.errors A d ≤ m) → q*(1421*r*C w) ≤ p*((95131*r+2842)*M)) ∧
    ((∀ d, r*m ≤ 2*r*Star.errors A d + 2*m) → p*((95131*r+2842)*M) < q*(1421*r*C w)))

theorem gap_of_good {p q r t : ℕ}
    (sep : p*(95131*r+2842)+2842*q < q*(96552*r))
    (good : Good π) (e : 2*(t*D) = 2842*k)
    (A : Star.XOR m n D) (W : Star.Port (2*(t*D)) ≃ Port k) : Gap p q r t π A W := by
  let M := 4*t*m
  let F := Star.balanceXOR A t
  let C (w : Fin n → Label π) := cost F W w
  have b := congrArg (r * ·) (base_eq e F)
  have enc (d : Fin n → Bool) :
      C (fun x => constant π (d x)) = base k n M + 2*(4*t*Star.errors A d) := by
    unfold C F
    rw [encode, Star.score_balance]
  have dec (w : Fin n → Label π) :
      base k n M + 2*(4*t*Star.errors A (fun x => majority (w x))) ≤ C w := by
    have z := decode good (Star.balanceXOR A t) W w
    rw [Star.score_balance] at z
    exact z
  have yes : (∃ d, r*Star.errors A d ≤ m) → ∃ w, 1421*r*C w ≤ (95131*r+2842)*M := by
    rintro ⟨d, hd⟩
    refine ⟨fun x => constant π (d x), ?_⟩
    rw [enc]
    unfold M
    nlinarith only [b, Nat.mul_le_mul_left (4*t) hd]
  have no : (∀ d, r*m ≤ 2*r*Star.errors A d + 2*m) →
      ∀ w, 96552*r*M ≤ 1421*r*C w + 2842*M := by
    intro h w
    have g := Nat.mul_le_mul_left (4*t) (h (fun x => majority (w x)))
    have l := Nat.mul_le_mul_left (1421*r) (dec w)
    unfold M at l ⊢
    nlinarith only [b, g, l]
  refine ⟨enc, dec, yes, no, fun hM w hw => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨u,hu⟩ := yes h
    change q*(1421*r*C w) ≤ p*((95131*r+2842)*M)
    nlinarith only [Nat.mul_le_mul_left (1421*r) (hw u), Nat.mul_le_mul_left p hu]
  · intro h
    change p*((95131*r+2842)*M) < q*(1421*r*C w)
    change 0 < M at hM
    nlinarith only [Nat.mul_lt_mul_of_pos_right sep hM, Nat.mul_le_mul_left q (no h w)]

/-- **Mixed block bills** (`lem:bill`). The same pairing and port bijection
work for every input of the specified occurrence degree. -/
theorem reduction (p q : ℕ) (_hp : q ≤ p) (_hq : 0 < q) (ratio : 95131*p < 96552*q) :
    ∃ r : ℕ, 0 < r ∧ p*(95131*r+2842)+2842*q < q*(96552*r) ∧
    ∀ D : ℕ, 0 < D → ∃ K : ℕ, ∀ s ≥ K, 0 < s ∧
      ∃ π : Pairing (s*D), Good π ∧ Thin π r ∧
      ∃ W : Star.Port (2*(1421*s*D)) ≃ Port (s*D),
      ∀ {m n : ℕ} (A : Star.XOR m n D), Gap p q r (1421*s) π A W := by
  let r := 2842*p+2842*q+1
  have sep : p*(95131*r+2842)+2842*q < q*(96552*r) := by
    have h := Nat.mul_le_mul_right r (show 95131*p + 1 ≤ 96552*q by omega)
    have e : 2842*p+2842*q < r := by unfold r; omega
    nlinarith only [h, e]
  refine ⟨r, by unfold r; omega, sep, fun D hd => ?_⟩
  obtain ⟨K, hK⟩ := graph r
  refine ⟨K+1, fun s hs => ⟨by omega, ?_⟩⟩
  obtain ⟨π, good, thin⟩ := hK (s*D) (le_trans (by omega : K ≤ s) (Nat.le_mul_of_pos_right s hd))
  have e : 2*(1421*s*D) = 2842*(s*D) := by ring
  have same : Fintype.card (Star.Port (2*(1421*s*D))) = Fintype.card (Port (s*D)) := by
    rw [port_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  exact ⟨π, good, thin, Fintype.equivOfCardEq same, fun A => gap_of_good sep good e A _⟩

end Dense.Bill
