module
public import TSP.Parity.SingleRate
public import TSP.Parity.DenseExistence
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Single
open Finset Dense.Draw
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
abbrev Pins := Fin 19 → Bool
abbrev Marks := Fin 3 → Bool

def pack (s : Pins) (p : Marks) : State :=
  ((((s 0,s 1,s 2),(s 3,s 4,s 5),p 0),s 6,s 7),
    (((s 8,s 9,s 10),(s 11,s 12,s 13),p 1),s 14,s 15),(s 16,s 17,s 18),p 2)

theorem bij : Function.Bijective (fun a : Pins × Marks => pack a.1 a.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨s,p⟩ ⟨t,q⟩ h
    simp only [pack,Prod.mk.injEq] at h
    rcases h with ⟨⟨⟨⟨h0,h1,h2⟩,⟨h3,h4,h5⟩,p0⟩,h6,h7⟩,⟨⟨⟨h8,h9,h10⟩,⟨h11,h12,h13⟩,p1⟩,
      h14,h15⟩,⟨h16,h17,h18⟩,p2⟩
    apply Prod.ext <;> funext i <;> fin_cases i <;> assumption
  simp [Pins,Marks,State,Middle,Side,Outer,Leaf]

def ok (s : State) := (side s.1).bit = (middle s.2).bit
def mixed (s : State) := (side s.1).mix + (middle s.2).mix
def mass (x z v : ℝ) (s : Pins) := ∑ p : Marks, price x z v (pack s p)

variable {x z v : ℝ} {k : ℕ}
theorem price_nn (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v) (s : State) :
    0 ≤ price x z v s := by
  have : 0 < v := by linarith
  unfold price cost
  split <;> positivity

theorem pay_pins (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v)
    (s : Pins) (p : Marks) (h : ok (pack s p)) :
    x^(∑ j, (s j).toNat) * z^mixed (pack s p) * v^(∑ j, (p j).toNat) ≤ mass x z v s := by
  apply le_trans _ (single_le_sum (f:=fun q => price x z v (pack s q))
    (fun _ _ => price_nn hx hz hv _) (mem_univ p))
  have a : (side (pack s p).1).pins + (middle (pack s p).2).pins = ∑ j, (s j).toNat := by
    simp [side,middle,outer,leaf,pack,graft,fork,port,socket,Fin.sum_univ_succ]
    omega
  have b : (side (pack s p).1).ports + (middle (pack s p).2).ports = ∑ j, (p j).toNat := by
    simp [side,middle,outer,leaf,pack,graft,fork,port,socket,Fin.sum_univ_three]
    omega
  unfold ok at h
  rw [price,ite_eq_left h,← a,← b,mixed,cost,cost,pow_add,pow_add,pow_add]
  exact le_of_eq (by ac_rfl)

abbrev Choices (k : ℕ) := Fin k → Marks
def state (s : Bank 19 k) (p : Choices k) (i : Fin k) := pack (fun j => s (i,j)) (p i)
def Valid (s : Bank 19 k) (p : Choices k) := ∀ i, ok (state s p i)
def penalty (s : Bank 19 k) (p : Choices k) := ∑ i, mixed (state s p i)
def ports (p : Choices k) := ∑ i, ∑ j, (p i j).toNat
def total (x z v : ℝ) (s : Bank 19 k) := ∏ i, mass x z v (fun j => s (i,j))

theorem mass_nn (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v) (s : Pins) :
    0 ≤ mass x z v s := sum_nonneg fun _ _ => price_nn hx hz hv _

theorem total_nn (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v) (s : Bank 19 k) :
    0 ≤ total x z v s := prod_nonneg fun _ _ => mass_nn hx hz hv _

theorem total_eq (k : ℕ) :
    ∑ s : Bank 19 k, total x z v s = W x z v ^ k := by
  have w : W x z v = ∑ s : Pins, mass x z v s := by
    let e := Equiv.ofBijective _ bij
    rw [W,← Equiv.sum_comp e,Fintype.sum_prod_type]
    rfl
  have t := Fintype.prod_sum (fun _ : Fin k => mass x z v)
  simp only [prod_const,card_univ,Fintype.card_fin,← w] at t
  rw [t]
  exact Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun _ => rfl

theorem total_le (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v)
    {s : Bank 19 k} {p : Choices k} (h : Valid s p) :
    x^weight s * z^penalty s p * v^ports p ≤ total x z v s := by
  have vp : 0 < v := by linarith
  have e : weight s = ∑ i, ∑ j, (s (i,j)).toNat := by
    rw [weight_sum]
    exact sum_congr rfl fun i _ => by
      rw [degree,card_filter]
      exact sum_congr rfl fun j _ => by cases s (i,j) <;> rfl
  rw [e,penalty,ports,← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,
    ← prod_mul_distrib,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => by positivity)
    (fun i _ => pay_pins hx hz hv (fun j => s (i,j)) (p i) (h i))
end Single
