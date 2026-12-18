module
public import TSP.Parity.BarrierCheck

@[expose] public section
noncomputable section
namespace TSP.Barrier
open Real
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

private theorem log_gap {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (close : 1000*t ≤ 1001*s) : log t - log s ≤ 1/1000 := by
  rw [← log_div ht.ne' hs.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans
  have := (div_le_iff₀ hs).mpr (show t ≤ (1001/1000)*s by linarith)
  linarith

/-- In the selected half-line, each slope loses at most 1/25000. -/
private theorem half {x : ℝ} (hx : 0 < x) {A d : ℕ} (hd : 0 < d) (ha : 1001*d ≤ A) :
    ∃ i, 0 < corner A d i ∧ ∀ n k t, bound i n k t = true →
      -(n:ℝ)/25000 ≤ (t - n*(k:ℝ)) * (log x - log (corner A d i)) := by
  have c : 1001*(d:ℝ) ≤ A := by exact_mod_cast ha
  by_cases h : (A : ℝ) ≤ x
  · refine ⟨true, by simp [corner]; omega, ?_⟩
    intro n k t hb
    simp only [bound,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hb
    have l : (n:ℝ)*k ≤ t := by exact_mod_cast hb.1
    have u : 25*(t:ℝ) ≤ 25*(n*k : ℝ)+n := by exact_mod_cast hb.2
    have e := log_gap hx (show 0 < (corner A d true : ℝ) by
      simp only [corner,↓reduceIte,Nat.cast_add]; positivity) (by
      simp only [corner,↓reduceIte,Nat.cast_add]; linarith)
    linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr l), u]
  · refine ⟨false, by simp [corner]; omega, ?_⟩
    intro n k t hb
    simp [bound] at hb
    have u : (t:ℝ) ≤ n*(k:ℝ) := by exact_mod_cast hb.1
    have l : 25*(n*k : ℝ) ≤ 25*(t:ℝ)+n := by exact_mod_cast hb.2
    have e := log_gap (show 0 < (corner A d false : ℝ) by exact_mod_cast
      (show 0 < corner A d false by simp [corner]; omega)) hx (by
      simp [corner, Nat.cast_sub (show d ≤ A by omega)]; linarith)
    linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr u), l]

private theorem log_margin {u n : ℝ} (hu : 0 < u) (hn : 0 < n)
    (g : 2001*u < 2000*n) : 1/2001 ≤ log n - log u := by
  rw [← log_div hn.ne' hu.ne']
  apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div]
  have := (div_le_iff₀ hn).mpr (show u ≤ (2000/2001)*n by linarith)
  linarith

private theorem lower {Z V : ℝ} {a b k d : ℕ} {f : ℝ} {w : Jet}
    (hZ : 0 < Z) (hV : 0 < V) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (P : Plane (log Z - log a) (log V - log b) f w)
    (u : -(w.n:ℝ)/25000 ≤ (w.u - w.n*(k:ℝ)) * (log Z - log a))
    (v : -(w.n:ℝ)/25000 ≤ (w.v - w.n*(k:ℝ)) * (log V - log b))
    (g : 2001*(d*(a*b)^k) < 2000*w.n) : 1 < f / (d*(Z*V)^k) := by
  cases P with
  | zero => simp at g
  | @pos f w hf hn plane =>
    have g' : 2001*((d:ℝ)*(a*b : ℝ)^k) < 2000*(w.n:ℝ) := by exact_mod_cast g
    have n : 0 < (w.n:ℝ) := by positivity
    have h := log_margin (by positivity) n g'
    apply (one_lt_div (by positivity)).mpr
    apply (log_lt_log_iff (by positivity) hf).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity)] at h ⊢
    apply lt_of_mul_lt_mul_left _ n.le
    linarith only [plane, u, v, n, mul_le_mul_of_nonneg_left h n.le]

theorem obstruction {p q A B : ℕ} (g : tests p q A B)
    (hA : 10010 ≤ A) (hB : 100100 ≤ B)
    {Z V : ℝ} (hZ : 0 < Z) (hV : 0 < V) : 1 < rate 4 Z V ^ p * rate 6 Z V ^ q := by
  obtain ⟨i,hi,ui⟩ := half hZ (show 0 < 10 by decide) hA
  obtain ⟨j,hj,uj⟩ := half hV (show 0 < 100 by decide) hB
  have e := g i j
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at e
  apply lt_of_lt_of_le _ (joint_le p q hZ hV)
  exact lower hZ hV hi hj (by unfold units factor scale; positivity)
    ((joint p q).plane hZ hV hi hj) (ui _ _ _ e.1.2) (uj _ _ _ e.2) e.1.1

/-- **Proposition** (`prop:barrier`). At x = 79/80 no common positive weights
    give contraction for the pure four-arm block or the 85 to 24 mixture. -/
theorem barrier {Z V : ℝ} (hZ : 0 < Z) (hV : 0 < V) :
    1 < rate 4 Z V ∧ 1 < rate 4 Z V ^ 85 * rate 6 Z V ^ 24 := by
  constructor
  · simpa using obstruction check₄ (by decide) (by decide) hZ hV
  · exact obstruction check₄₆ (by decide) (by decide) hZ hV

end TSP.Barrier
