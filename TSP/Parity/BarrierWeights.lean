module
public import TSP.Parity.Barrier

@[expose] public section
noncomputable section
namespace TSP.Barrier
open TSP.Mix
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

/-- The unscaled rate on the profiles from the ordered enumeration. -/
def maximum (z v : ℝ) (l : List MD) :=
  l.foldr (fun md t => max (z^md.1*v^md.2) t) 0

def count (h : ℕ) (x z v : ℝ) (l : List Profile) :=
  l.foldr (fun a t => a.2.1 * (1+3*x^2*z)^(2*h-a.1) * (x^3+3*x*z)^a.1 *
    maximum z v a.2.2 + t) 0

def R (x : ℝ) (h : ℕ) (z v : ℝ) :=
  count h x z v (enumerate h) / ((1+x^2)^(3*h)*(z*v)^(h/2))

private theorem best_eq (h : ℕ) (z v : ℝ) (l : List MD)
    (ok : ∀ a ∈ l, a.1+a.2 ≤ 3*h) :
    best h (scale*z) (scale*v) l = (scale:ℝ)^(3*h)*maximum z v l := by
  induction l with
  | nil => simp [best,maximum]
  | cons a l ih =>
    rw [List.forall_mem_cons] at ok
    have e : 3*h-a.1-a.2+a.1+a.2 = 3*h := by omega
    have f := congrArg (fun n => (scale:ℝ)^n) e
    simp only [pow_add] at f
    simp only [best,maximum,List.foldr_cons] at *
    rw [ih ok.2,mul_max_of_nonneg _ _ (by positivity)]
    congr 1
    simp only [option,Form.mul,Form.const,Form.eval_pow,Form.z,Form.v,Nat.cast_pow,mul_pow]
    linear_combination z^a.1*v^a.2*f

private theorem leaves_eq (h : ℕ) (z v : ℝ) (a : Profile) (ok : a.1 ≤ 2*h) :
    (leaves h a).eval (scale*z) (scale*v) =
    (80^3*(scale:ℝ))^(2*h) *
      (a.2.1*(1+3*(79/80)^2*z)^(2*h-a.1)*((79/80)^3+3*(79/80)*z)^a.1) := by
  have e : evenLeaf.eval (scale*z) (scale*v) =
      80^3*(scale:ℝ)*(1+3*(79/80)^2*z) := by
    simp only [evenLeaf,Form.mul,Form.const,Form.z,Form.add]
    push_cast
    ring
  have o : oddLeaf.eval (scale*z) (scale*v) =
      80^3*(scale:ℝ)*((79/80)^3+3*(79/80)*z) := by
    simp only [oddLeaf,Form.mul,Form.const,Form.z,Form.add]
    push_cast
    ring
  simp only [leaves,Form.mul,Form.const,Form.eval_pow,e,o]
  rw [mul_pow (80^3*(scale:ℝ)) _ (2*h-a.1),mul_pow (80^3*(scale:ℝ)) _ a.1]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel ok, pow_add]
  ring

private theorem numerator_eq (h : ℕ) (z v : ℝ) (l : List Profile)
    (ok : ∀ a ∈ l, a.1 ≤ 2*h ∧ ∀ md ∈ a.2.2, md.1+md.2 ≤ 3*h) :
    numerator h (scale*z) (scale*v) l =
    (80^3*(scale:ℝ))^(2*h) * (scale:ℝ)^(3*h) * count h (79/80) z v l := by
  induction l with
  | nil => simp [numerator,count]
  | cons a l ih =>
    rw [List.forall_mem_cons] at ok
    simp only [numerator,count,List.foldr_cons] at *
    rw [ih ok.2, best_eq _ _ _ _ ok.1.2, leaves_eq _ _ _ _ ok.1.1]
    ring

theorem rate_eq (h : ℕ) (z v : ℝ) (hh : h = 4 ∨ h = 6) :
    rate h (scale*z) (scale*v) = R (79/80) h z v := by
  have ok : ∀ a ∈ profiles h, a.1 ≤ 2*h ∧ ∀ md ∈ a.2.2, md.1+md.2 ≤ 3*h := by
    rcases hh with rfl|rfl <;> decide +kernel
  have e : enumerate h = profiles h := by
    rcases hh with rfl|rfl
    · exact allFour
    · exact allSix
  have d : (factor h:ℝ)*(scale*z*(scale*v))^(h/2) =
      ((80^3*(scale:ℝ))^(2*h) * (scale:ℝ)^(3*h)) *
        ((1+(79/80)^2)^(3*h)*(z*v)^(h/2)) := by
    rcases hh with rfl|rfl <;> unfold factor <;> push_cast <;> ring
  rw [rate,R,e,d,numerator_eq h z v _ ok,mul_div_mul_left _ _ (by unfold scale; positivity)]

/-- The product obstruction for the unscaled weights. -/
theorem inequalities {z v : ℝ} (hz : 0 < z) (hv : 0 < v) :
    1 < R (79/80) 4 z v ∧ 1 < R (79/80) 4 z v ^ 85 * R (79/80) 6 z v ^ 24 := by
  rw [← rate_eq 4 z v (.inl rfl), ← rate_eq 6 z v (.inr rfl)]
  exact barrier (by unfold scale; positivity) (by unfold scale; positivity)

theorem mixture {z v : ℝ} (hz : 0 < z) (hv : 0 < v)
    {a c : ℕ} (h : 0 < a+c) (g : 85*c ≤ 24*a) :
    1 < R (79/80) 4 z v ^ a * R (79/80) 6 z v ^ c := by
  obtain ⟨p, q⟩ := inequalities hz hv
  by_cases e : c = 0
  · subst c
    simpa using (one_lt_pow₀ p (show a ≠ 0 by omega))
  have t : 0 < R (79/80) 6 z v := by
    rw [← rate_eq _ _ _ (.inr rfl)]
    exact rate_pos 6 (by unfold scale; positivity) (by unfold scale; positivity) rfl
  have s := one_lt_mul_of_lt_of_le (one_lt_pow₀ q e)
    (one_le_pow₀ (n := 24*a-85*c) p.le)
  apply (one_lt_pow_iff_of_nonneg
    (mul_nonneg (pow_nonneg (zero_le_one.trans p.le) a) (pow_nonneg t.le c))
    (show (24:ℕ) ≠ 0 by decide)).mp
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a, Nat.mul_comm c,
      ← Nat.sub_add_cancel g, pow_add, mul_assoc, mul_comm]
  simpa only [mul_pow, ← pow_mul] using s

def limit (a c : ℕ) : ℝ :=
  1 + 1 / (2*(4+9*(13*(a:ℝ)+20*c)/(4*a+6*c)))

/-- **Proposition** (`prop:barrier`). The ceiling for common weights on the
    mixed profiles with the metric baseline 4 + 9(13a + 20c)/(4a + 6c). -/
theorem ceiling {z v : ℝ} (hz : 0 < z) (hv : 0 < v)
    {a c : ℕ} (h : 0 < a+c)
    (test : R (79/80) 4 z v ^ a * R (79/80) 6 z v ^ c ≤ 1) :
    24*a < 85*c ∧ limit a c < 16443/16201 := by
  have lt : 24*a < 85*c := lt_of_not_ge fun g => (mixture hz hv h g).not_ge test
  refine ⟨lt, ?_⟩
  have hu : 24*(a:ℝ) < 85*c := by exact_mod_cast lt
  have he : 0 < 4*(a:ℝ)+6*c := by exact_mod_cast (show 0 < 4*a+6*c by omega)
  unfold limit
  field_simp
  rw [mul_comm 6 (c:ℝ)] at he
  field_simp
  linarith

end TSP.Barrier
