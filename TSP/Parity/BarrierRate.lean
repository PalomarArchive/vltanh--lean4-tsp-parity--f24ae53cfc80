module
public import TSP.Parity.BarrierPlane
public import TSP.Profiles

@[expose] public section
noncomputable section
namespace TSP.Barrier
open TSP.Mix Form
set_option maxHeartbeats 2000000

/-- At x = 79/80 the coordinates are z and v in millionths. The leaf
    polynomials have the common denominator 80³ times the scale. -/
def scale : ℕ := 10^6
def evenLeaf := (const (80^3*scale)).add ((const (3*79^2*80)).mul z)
def oddLeaf := (const (79^3*scale)).add ((const (3*79*80^2)).mul z)
def leaves (h : ℕ) (a : Profile) :=
  ((const a.2.1).mul (evenLeaf.pow (2*h-a.1))).mul (oddLeaf.pow a.1)

/-- A completion contributes z^m v^d with common denominator scale^(3h). -/
def option (h : ℕ) (md : MD) :=
  ((const (scale^(3*h-md.1-md.2))).mul (z.pow md.1)).mul (v.pow md.2)

def best (h : ℕ) (Z V : ℝ) (l : List MD) : ℝ :=
  l.foldr (fun md t => max ((option h md).eval Z V) t) 0

def numerator (h : ℕ) (Z V : ℝ) (l : List Profile) : ℝ :=
  l.foldr (fun a t => (leaves h a).eval Z V * best h Z V a.2.2 + t) 0

def fixed (h : ℕ) (l : List Profile) : Form :=
  l.foldr (fun a t =>
    ((leaves h a).mul (a.2.2.head?.map (option h) |>.getD (const 0))).add t) (const 0)

def factor (h : ℕ) := scale^(4*h)*(80^2+79^2)^(3*h)
def profiles (h : ℕ) := if h = 4 then shapes4 else shapes6

/-- Normalized maximum at x = 79/80, in the coordinates Z = 10⁶ b/v
    and V = 10⁶ v. The options in each profile are its Pareto frontier. -/
def rate (h : ℕ) (Z V : ℝ) :=
  numerator h Z V (profiles h) / ((factor h : ℝ)*(Z*V)^(h/2))

def joint (p q : ℕ) :=
  ((fixed 4 shapes4).pow p).mul ((fixed 6 shapes6).pow q)
def units (p q : ℕ) := (factor 4)^p * (factor 6)^q
def power (p q : ℕ) := 2*p + 3*q

variable {Z V : ℝ}
theorem Form.nonneg (a : Form) (hZ : 0 < Z) (hV : 0 < V) : 0 ≤ a.eval Z V := by
  have b := a.plane hZ hV (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0)
  generalize a.eval Z V = t at *
  generalize a.jet 1 1 = k at b
  cases b with
  | zero => exact le_rfl
  | pos hf _ _ => exact hf.le

theorem fixed_le (h : ℕ) (l : List Profile) (hZ : 0 < Z) (hV : 0 < V) :
    (fixed h l).eval Z V ≤ numerator h Z V l := by
  induction l with
  | nil => simp [fixed, numerator, const]
  | cons a l ih =>
    apply add_le_add _ ih
    apply mul_le_mul_of_nonneg_left _ ((leaves h a).nonneg hZ hV)
    cases a.2.2 with
    | nil => simp [best, const]
    | cons i t => exact le_max_left _ _

theorem rate_pos (h : ℕ) (hZ : 0 < Z) (hV : 0 < V)
    (h₀ : (profiles h).head? = some (0,1,[(0,0)])) : 0 < rate h Z V := by
  have ha : 0 < evenLeaf.eval Z V := by
    simp only [evenLeaf,Form.add,Form.mul,Form.const,Form.z,scale]
    positivity
  apply div_pos _ (by unfold factor scale; positivity)
  cases he : profiles h with
  | nil => simp [he] at h₀
  | cons a l =>
    simp only [he, List.head?_cons, Option.some.injEq] at h₀
    subst a
    have h₁ : 0 < (leaves h (0,1,[(0,0)])).eval Z V := by
      simp only [leaves, Form.mul, Form.const, Form.eval_pow, pow_zero, Nat.cast_one]
      positivity
    have h₂ : 0 < best h Z V [(0,0)] := by
      apply lt_of_lt_of_le _ (le_max_left _ _)
      simp only [option,Form.mul, Form.const, Form.eval_pow, scale]
      positivity
    exact add_pos_of_pos_of_nonneg (mul_pos h₁ h₂)
      (((fixed h l).nonneg hZ hV).trans (fixed_le _ _ hZ hV))

theorem joint_le (p q : ℕ) (hZ : 0 < Z) (hV : 0 < V) :
    (joint p q).eval Z V / ((units p q : ℝ)*(Z*V)^(power p q))
    ≤ rate 4 Z V ^ p * rate 6 Z V ^ q := by
  have a := fixed_le 4 shapes4 hZ hV
  have b := fixed_le 6 shapes6 hZ hV
  have g₁ := (fixed 4 shapes4).nonneg hZ hV
  have g₂ := (fixed 6 shapes6).nonneg hZ hV
  simp only [joint, Form.mul, Form.eval_pow, units, power, rate, profiles,
    div_pow, Nat.cast_mul, Nat.cast_pow, mul_pow, pow_add, pow_mul, div_mul_div_comm]
  rw [mul_mul_mul_comm ((factor 4 : ℝ)^p)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ g₁ a p) (pow_le_pow_left₀ g₂ b q)
      (pow_nonneg g₂ q) (pow_nonneg (g₁.trans a) p)) (by positivity)

end TSP.Barrier
