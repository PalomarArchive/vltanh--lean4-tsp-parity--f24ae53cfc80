module

public import TSP.Completeness

@[expose] public section

/-! Corollary 9. Rescale lengths 1 and 2 to c+d and 2c+d
    respectively. Then β = (2c+d)/(2(c+d)), so 2β-1 = c/(c+d).
    Ratios are written as (q+r)/q. -/
namespace TSP.Rescale

variable {kind : Family} {path : Bool}

theorem sharpened (c d x y z : Nat) (hx : c+d ≤ x) (hy : c+d ≤ y)
    (hz : z ≤ 2*c+d) : (2*(c+d))*z ≤ (2*c+d)*(x+y) := by
  have h := Nat.mul_le_mul_left (2*(c+d)) hz
  rw [Nat.mul_comm (2*(c+d)) (2*c+d)] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left (2*c+d) (by omega))

theorem from_rescaled (q r c d output reference n : Nat) (hn : n ≤ reference)
    (alg : q*(c*output + d*n) ≤ (q+r)*(c*reference + d*n)) :
    (q*c)*output ≤ (q*c+r*(c+d))*reference := by
  have h := Nat.mul_le_mul_left (r*d) hn
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at h alg ⊢
  omega

def WeightedApprox (q r c d : Nat) (solve : Solver kind path) : Prop :=
  ∀ (t : Target kind path) (ref : Tour t),
    let steps := if path then t.g.n - 1 else t.g.n
    q * (c*(solve t).cost + d*steps) ≤ (q+r) * (c*ref.cost + d*steps)

theorem along_lower (g : Metric) (first i : Fin g.n) (tail : List (Fin g.n))
    (nd : (i :: tail).Nodup)
    (fresh : first ∉ tail) (ne : i ≠ first ∨ tail ≠ []) :
    tail.length + 1 ≤ g.along (some first) i tail := by
  induction tail generalizing i with
  | nil =>
    have h : g.d i first ≠ 0 := fun he => (ne.resolve_right (by simp)) ((g.diag i first).mp he)
    simp only [Metric.along, List.length_nil]
    omega
  | cons j js ih =>
    rw [List.nodup_cons] at nd
    simp only [List.mem_cons, not_or] at fresh
    have h : g.d i j ≠ 0 := fun he => nd.1 (List.mem_cons.mpr (.inl ((g.diag i j).mp he)))
    have ht := ih j nd.2 fresh.2 (.inl (Ne.symm fresh.1))
    rw [Metric.along, List.length_cons]
    omega

theorem along_open (g : Metric) (i : Fin g.n) (tail : List (Fin g.n))
    (nd : (i :: tail).Nodup) : tail.length ≤ g.along none i tail := by
  induction tail generalizing i with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    rw [List.nodup_cons] at nd
    have h : g.d i j ≠ 0 := fun he => nd.1 (List.mem_cons.mpr (.inl ((g.diag i j).mp he)))
    have ht := ih j nd.2
    rw [Metric.along, List.length_cons]
    omega

theorem labels_unique (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨u,_,hu⟩ := List.mem_map.mp h
      have hh : u.val + 1 = 0 := congrArg Fin.val hu
      omega
    · unfold List.Nodup at *
      apply List.pairwise_map.mpr
      apply ih.imp
      intro i j ne eq
      have he : i.val + 1 = j.val + 1 := congrArg Fin.val eq
      exact ne (Fin.ext (Nat.succ.inj he))

theorem tour_lower {t : Target kind path} (ref : Tour t) :
    (if path then t.g.n - 1 else t.g.n) ≤ ref.cost := by
  have len := ref.visits.length_eq
  rw [List.length_finRange] at len
  have nd := ref.visits.symm.nodup (labels_unique t.g.n)
  have size := t.g.size
  unfold Tour.cost
  cases ho : ref.order with
  | nil => rw [ho, List.length_nil] at len; omega
  | cons i js =>
    rw [ho] at nd
    rw [ho, List.length_cons] at len
    cases path with
    | false =>
      have h : js ≠ [] := by intro h; rw [h, List.length_nil] at len; omega
      have hb := along_lower t.g i i js nd (List.nodup_cons.mp nd).1 (.inr h)
      simp only [Bool.false_eq_true, ite_false]
      omega
    | true =>
      have hb := along_open t.g i js nd
      simp only [ite_true]
      omega

theorem unscale (q r c d : Nat) (solve : Solver kind path)
    (alg : WeightedApprox q r c d solve) :
    Approximates (q*c + r*(c+d)) (q*c) solve :=
  fun t ref => from_rescaled _ _ _ _ _ _ _ (tour_lower ref) (alg t ref)

/-- This bound specializes at D = 402 and D = 410. -/
theorem beta {q r c d : Nat} (ratio : kind.D * (r*(c+d)) < q*c)
    {I X : Type} (g : GapFamily I X (precision (q*c+r*(c+d)) (q*c)))
    (build : ∀ i, Construction (g.source i) kind path (precision (q*c+r*(c+d)) (q*c)))
    (solve : Solver kind path)
    (fast : g.efficient (fun i => (build i).accept (q*c+r*(c+d)) (q*c) solve)) :
    ¬ WeightedApprox q r c d solve := by
  have strict : (q*c+r*(c+d))*kind.D < q*c*(kind.D+1) := by
    rw [Nat.add_mul, Nat.mul_comm (r*(c+d)), Nat.mul_add (q*c), Nat.mul_one]
    omega
  exact fun alg => transfer g build strict solve fast (unscale _ _ _ _ solve alg)
end TSP.Rescale
