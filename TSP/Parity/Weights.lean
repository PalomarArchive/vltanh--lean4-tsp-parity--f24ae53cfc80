module
public import TSP.Parity.Contraction
public import TSP.Parity.BarrierWeights

@[expose] public section
noncomputable section
namespace TSP.Mix

def RowAllowed (r : Row) : Prop :=
  r = first ∨ r = middle ∨ r = penultimate ∨ r = endpoint

/-- Barycentric coordinates with denominator normalized to one. -/
theorem select_row {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ (r : Row) (u w : ℝ), RowAllowed r ∧ 0 ≤ u ∧ 0 < w ∧
      (r.den:ℝ)*(u+w) = 1 ∧ point r u w = x ∧ Contracts r u w ∧
      1 ≤ r.a / x ^ r.k ∧ r.num / (r.c * x ^ r.i) ≤ 1 ∧
      0 < r.num / (r.c * x ^ r.i) / (r.a / x ^ r.k) ∧
      r.num / (r.c * x ^ r.i) / (r.a / x ^ r.k) ≤ x^2 := by
  have xp (n : ℕ) := pow_le_one₀ hx.le hx1 (n := n)
  have coord (r : Row) (lo hi : ℕ) (a : r.lo = lo) (b : r.hi = hi) (d : r.den = 20)
      (hl : (lo:ℝ) < 20*x) (hr : 20*x ≤ (hi:ℝ)) :
      ∃ u w : ℝ, 0 ≤ u ∧ 0 < w ∧ (r.den:ℝ)*(u+w) = 1 ∧ point r u w = x := by
    have lt : 0 < (hi:ℝ)-lo := by linarith
    refine ⟨(hi-20*x)/(20*(hi-lo)), (20*x-lo)/(20*(hi-lo)),
      div_nonneg (by linarith) (by positivity), div_pos (by linarith) (by positivity), ?_, ?_⟩
    · rw [d]; push_cast; field_simp; ring
    · unfold point
      rw [a,b,d,← mul_add (↑(20:ℕ):ℝ)]
      have den : (20:ℝ)*((hi-20*x)/(20*(hi-lo))+(20*x-lo)/(20*(hi-lo))) = 1 := by
        field_simp; ring
      push_cast
      rw [den, div_one]
      field_simp
      ring
  by_cases a : 20*x ≤ 9
  · obtain ⟨u,w,hu,hw,hd,e⟩ := coord first 0 9 rfl rfl rfl (by norm_num; positivity) (by simpa)
    refine ⟨first,u,w,.inl rfl,hu,hw,hd,e,(contracts hu hw).1,?_⟩
    norm_num [first]
    constructor
    · exact (one_le_div (by positivity)).mpr (by linarith [xp 2])
    exact ⟨by positivity, by linarith [sq_nonneg x]⟩
  by_cases b : 20*x ≤ 12
  · obtain ⟨u,w,hu,hw,hd,e⟩ := coord middle 9 12 rfl rfl rfl (by norm_num; linarith) (by simpa)
    refine ⟨middle,u,w,.inr (.inl rfl),hu,hw,hd,e,(contracts hu hw).2.1,?_⟩
    change 1 ≤ (↑(2:ℕ):ℝ)/x^3 ∧ _
    simp only [middle,Nat.cast_ofNat,Nat.cast_one]
    rw [show (1:ℝ)/(6*x^2)/(2/x^3) = x/12 by field_simp; norm_num]
    exact ⟨(one_le_div (by positivity)).mpr (by linarith [xp 3]),
      (div_le_one (by positivity)).mpr (by nlinarith), by positivity, by nlinarith⟩
  have last_part : 1 ≤ 1/x^4 ∧ 10/(151*x^4) ≤ 1 ∧ 0 < 10/(151*x^4)/(1/x^4) ∧
      10/(151*x^4)/(1/x^4) ≤ x^2 := by
    rw [show (10:ℝ)/(151*x^4)/(1/x^4) = 10/151 by field_simp]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/5) (show 3/5 ≤ x by linarith) 4
    exact ⟨(one_le_div (by positivity)).mpr (xp 4), (div_le_one (by positivity)).mpr
      (by linarith), by norm_num, by nlinarith⟩
  by_cases c : 20*x ≤ 19
  · obtain ⟨u,w,hu,hw,hd,e⟩ := coord penultimate 12 19 rfl rfl rfl (by norm_num; linarith) (by simpa)
    exact ⟨penultimate,u,w,.inr (.inr (.inl rfl)),hu,hw,hd,e,(contracts hu hw).2.2.1,
      by simpa [penultimate] using last_part⟩
  obtain ⟨u,w,hu,hw,hd,e⟩ := coord endpoint 19 20 rfl rfl rfl (by norm_num; linarith)
    (by norm_num; linarith)
  exact ⟨endpoint,u,w,.inr (.inr (.inr rfl)),hu,hw,hd,e,(contracts hu hw).2.2.2,
    by simpa [endpoint] using last_part⟩

end TSP.Mix
