module
public import Parity.Moment

@[expose] public section
noncomputable section
open Finset
namespace Star
variable {k : ℕ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 5000

/-- Each side has k disjoint stars. For star i the three sorts of edges
    are its port, the three spokes, and the three stubs at each leaf. -/
structure Side (k : ℕ) where
  port : Fin k → Bool
  spoke : Fin k → Triple
  stub : Bank k

def mixed (b : Bool) (t : Triple) : ℕ :=
  if ∀ i, t i = b then 0 else 1

def cost (p : Bool) (a : Triple) (s : Bits) : ℕ :=
  mixed p a + ∑ i, mixed (a i) (s i)
def M (a : Side k) := ∑ i, cost (a.port i) (a.spoke i) (a.stub i)
def D (a : Side k) := ∑ i, (a.port i).toNat

/-- The matching is a bijection from left to right stubs, so endpoints
    are always distinct. A labeling has the same bit at both ends. -/
def Good (π : Pairing k) := ∀ a b : Side k, agrees π a.stub b.stub →
    min (D a + D b) (2*k - (D a + D b)) ≤ M a + M b

/-- Connectivity via the zero-boundary criterion for vertex cuts.
    Constancy at each vertex equates all four incidence bits. -/
def uniform (a : Side k) (v : Bool) :=
  ∀ i, a.port i = v ∧ (∀ j, a.spoke i j = v) ∧ ∀ j l, a.stub i j l = v
def Connected (π : Pairing k) := ∀ a b : Side k, agrees π a.stub b.stub →
    M a + M b = 0 → ∃ v, uniform a v ∧ uniform b v

private theorem local_bounds : ∀ (p : Bool) (a : Triple) (s : Bits),
    split s + opp s ≤ cost p a s ∧ p.toNat + split s ≤ cost p a s + pos s := by
  decide +kernel

theorem side_bounds (a : Side k) :
    (∑ i, split (a.stub i)) + (∑ i, opp (a.stub i)) ≤ M a ∧
    D a + (∑ i, split (a.stub i)) ≤ M a + ∑ i, pos (a.stub i) := by
  simp only [D, M, ← sum_add_distrib]
  exact ⟨sum_le_sum fun _ _ => (local_bounds _ _ _).1,
         sum_le_sum fun _ _ => (local_bounds _ _ _).2⟩

theorem bad_excess {a b : Side k}
    (h : M a + M b < min (D a + D b) (2*k - (D a + D b))) :
    excess a.stub b.stub := by
  have := side_bounds a
  have := side_bounds b
  unfold excess
  omega

def flip (a : Side k) : Side k :=
  ⟨fun i => !(a.port i), fun i j => !(a.spoke i j), fun i j l => !(a.stub i j l)⟩

theorem flip_counts (a : Side k) :
    M (flip a) = M a ∧ D (flip a) + D a = k ∧
    weight (flip a).stub + weight a.stub = 9*k := by
  have h (b : Bool) (t : Triple) : mixed (!b) (fun j => !(t j)) = mixed b t := by
    simp [mixed]
  have e (s : Bits) : ones (fun i j => !(s i j)) + ones s = 9 := by
    revert s; decide +kernel
  have f (p : Bool) : (!p).toNat + p.toNat = 1 := by cases p <;> rfl
  simp only [M, D, flip, cost, h, weight, ← sum_add_distrib, e, f]
  simp [Nat.mul_comm]

theorem connected {π : Pairing k} (good : Good π) : Connected π := by
  intro a b h hm
  have g := good a b h
  have force (s : Side k) (hs : M s = 0) (v : Bool)
      (hp : ∀ i, s.port i = v) : uniform s v := by
    intro i
    have l := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun i => cost (s.port i) (s.spoke i) (s.stub i)) (by intros; omega)).mp hs i
        (mem_univ _)
    unfold cost at l
    have hp' : mixed (s.port i) (s.spoke i) = 0 := by omega
    simp [mixed] at hp'
    have hall := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun j => mixed (s.spoke i j) (s.stub i j)) (by intros; omega)).mp
      (by omega) 
    refine ⟨hp i, fun j => (hp' j).trans (hp i), fun j l => ?_⟩
    have hh := hall j (mem_univ _)
    simp [mixed] at hh
    exact (hh l).trans ((hp' j).trans (hp i))
  have zero (s : Side k) (z : D s = 0) : ∀ i, s.port i = false := by
    intro i
    have l := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun i => (s.port i).toNat) (by intros; omega)).mp z i (mem_univ _)
    cases e : s.port i <;> simp [e] at l ⊢
  have one (s : Side k) (z : D (flip s) = 0) : ∀ i, s.port i = true := by
    intro i; simpa [flip] using zero (flip s) z i
  have fa := flip_counts a
  have fb := flip_counts b
  by_cases q : D a + D b = 0
  · exact ⟨false, force _ (by omega) _ (zero a (by omega)), force _ (by omega) _ (zero b (by omega))⟩
  · exact ⟨true, force _ (by omega) _ (one a (by omega)), force _ (by omega) _ (one b (by omega))⟩

theorem failures_nn (π : Pairing k) : 0 ≤ failures π :=
  sum_nonneg fun _ _ => loss_nn _ _

theorem good_of_small {π : Pairing k} (h : failures π < 1) : Good π := by
  classical
  have exclude (a b : Side k) (ok : agrees π a.stub b.stub)
      (bad : M a + M b < min (D a + D b) (2*k - (D a + D b)))
      (half : 2*weight a.stub ≤ 9*k) : False := by
    have e := bad_excess bad
    have low (s : Bits) : pos s ≤ ones s := by revert s; decide +kernel
    have small (s : Bank k) : (∑ i, pos (s i)) ≤ weight s :=
      sum_le_sum fun i _ => low _
    have t := small a.stub
    have u := small b.stub
    have ww := agrees_weight ok
    have mem : weight a.stub ∈ classes k := mem_Icc.mpr
      ⟨by have := e.1; omega, by omega⟩
    have h0 : loss π (weight a.stub) ≤ failures π :=
      single_le_sum (f := loss π) (fun j _ => loss_nn _ _) mem
    have hlo : 1 ≤ loss π (weight a.stub) := by
      unfold loss
      apply le_trans _ (single_le_sum (fun i _ => sum_nonneg fun j _ => by
        split <;> norm_num) (mem_univ a.stub))
      apply le_trans _ (single_le_sum (fun j _ => by split <;> norm_num) (mem_univ b.stub))
      simp [ok,e]
    exact (not_lt_of_ge (hlo.trans h0)) h
  intro a b ok
  by_contra! bad
  by_cases half : 2*weight a.stub ≤ 9*k
  · exact exclude a b ok bad half
  have fa := flip_counts a
  have fb := flip_counts b
  apply exclude (flip a) (flip b) _ (by omega) (by omega)
  intro e
  exact congrArg Bool.not (ok e)

end Star
