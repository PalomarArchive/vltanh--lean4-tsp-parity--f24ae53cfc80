module

public import TSP.Problem
public import TSP.Budget

@[expose] public section

/-! A decision procedure from a cost comparison on the supplied target. -/
namespace TSP
variable {kind : Family} {path : Bool} {X : Type} {k p q : Nat} {d : Density}

theorem Evidence.lower {w : Wiring X} {D charge : Nat} (h : Evidence w D charge d) :
    D*w.eqs.length + d.H * (2*w.violations w.decode) ≤ d.H * charge := by
  cases h with
  | ledger l base paid =>
    rw [base]
    exact Nat.le_trans l.sound (Nat.mul_le_mul_left _ paid)
  | jumps mixed j dc de ds v amp check eq deficit base paid =>
    have := w.jump_bound mixed j dc de ds amp check eq deficit
    rw [base, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

theorem Readout.sound {s : Source X} {D : Nat} (z : Readout s D d) :
    D*s.m + d.H * (2*s.unsat z.w.decode) ≤ d.H * z.charge := by
  have h := z.paid.lower
  rw [z.size, z.same] at h
  exact h

/-- The assignment bound has an allowance of m/k in the cost units of the ledger.
    The projected charge has the same allowance. -/
structure Construction (s : Source X) (kind : Family) (path : Bool) (k : Nat)
    (d : Density := .tree) where
  target : Target kind path
  rate : Nat
  units : Nat
  rate_pos : 0 < rate
  units_pos : 0 < units
  encode : ∀ σ, ∃ tour : Tour target,
    k * (d.H * (units * tour.cost)) ≤ k * (rate * (kind.base d*s.m + d.H*(42*s.unsat σ))) +
      d.H * (rate*s.m)
  extract : Tour target → Readout s (kind.base d) d
  project : ∀ tour, k * (rate * (extract tour).charge) ≤
    k * (units * tour.cost) + rate*s.m

/-- The integral gap absorbs both residual allowances. -/
theorem separate (D H p q k : Nat) (hk : 2*H*p + 2*H*q < k)
    (ratio : p*D < q*(D+H)) :
    p*(k*D+2*H) + q*(2*H) < q*(k*(D+H)) := by
  have hm := Nat.mul_le_mul_left k (show p*D + 1 ≤ q*(D+H) by omega)
  rw [Nat.mul_add, Nat.mul_one] at hm
  rw [Nat.mul_add p, Nat.mul_comm p (2*H), Nat.mul_comm q (2*H),
    Nat.mul_left_comm p k, Nat.mul_left_comm q k]
  omega

namespace Construction
variable {s : Source X} (c : Construction s kind path k d)

def mass := c.rate * s.m
def price (t : Tour c.target) := k * (d.H * (c.units * t.cost))

theorem small (h : s.Yes k) : ∃ t, c.price t ≤ (k*kind.base d + 2*d.H)*c.mass := by
  obtain ⟨σ,hσ⟩ := h
  obtain ⟨t,ht⟩ := c.encode σ
  refine ⟨t, Nat.le_trans ht ?_⟩
  have hl := Nat.mul_le_mul_left d.H (Nat.mul_le_mul_left c.rate hσ)
  unfold mass
  rw [Nat.mul_add c.rate, Nat.mul_add k, Nat.add_mul, Nat.mul_assoc 2]
  have h1 : k*(c.rate*(kind.base d*s.m)) = k*kind.base d*(c.rate*s.m) := by ac_rfl
  have h2 : k*(c.rate*(d.H*(42*s.unsat σ))) = d.H*(c.rate*(42*k*s.unsat σ)) := by ac_rfl
  rw [h1, h2]
  omega

theorem large (h : s.No k) (t : Tour c.target) :
    k*(kind.base d + d.H)*c.mass ≤ c.price t + 2*d.H*c.mass := by
  let z := c.extract t
  have hσ := h z.w.decode
  have h0 : k*s.m ≤ k*(2*s.unsat z.w.decode)+s.m := by
    rw [Nat.mul_assoc 21, Nat.mul_assoc 42] at hσ
    rw [← Nat.mul_assoc k, Nat.mul_comm k 2, Nat.mul_assoc 2]
    omega
  have hl := Nat.mul_le_mul_left d.H (Nat.mul_le_mul_left c.rate h0)
  have he := Nat.mul_le_mul_left k (Nat.mul_le_mul_left c.rate z.sound)
  have hp := Nat.mul_le_mul_left d.H (c.project t)
  change d.H * (k * (c.rate * z.charge)) ≤ _ at hp
  rw [Nat.mul_add c.rate, Nat.mul_add d.H] at hl
  rw [Nat.mul_add c.rate, Nat.mul_add k] at he
  rw [Nat.mul_add d.H] at hp
  unfold mass price
  rw [Nat.mul_add k, Nat.add_mul, Nat.mul_assoc 2]
  have h1 : k*kind.base d*(c.rate*s.m) = k*(c.rate*(kind.base d*s.m)) := by ac_rfl
  have h2 : k*d.H*(c.rate*s.m) = d.H*(c.rate*(k*s.m)) := by ac_rfl
  rw [h1, h2]
  rw [Nat.mul_left_comm c.rate d.H, Nat.mul_left_comm c.rate d.H,
    Nat.mul_left_comm k d.H, Nat.mul_left_comm k d.H] at he
  rw [Nat.mul_left_comm c.rate k (2*s.unsat _)] at hl
  rw [Nat.mul_left_comm k d.H]
  omega

def accept (p q : Nat) (o : Tour c.target) : Bool :=
  decide (q * c.price o ≤ p * ((k*kind.base d + 2*d.H)*c.mass))

theorem yes (o : Tour c.target) (approx : ∀ u : Tour c.target, q*o.cost ≤ p*u.cost)
    (h : s.Yes k) : c.accept p q o = true := by
  obtain ⟨t,ht⟩ := c.small h
  have bound : q * c.price o ≤ p * c.price t := by
    unfold price
    rw [Nat.mul_left_comm q k, Nat.mul_left_comm p k, Nat.mul_left_comm q d.H,
      Nat.mul_left_comm p d.H, Nat.mul_left_comm q c.units, Nat.mul_left_comm p c.units]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (approx t)))
  exact decide_eq_true (Nat.le_trans bound (Nat.mul_le_mul_left p ht))

theorem no (o : Tour c.target) (hk : 2*d.H*p + 2*d.H*q < k)
    (hr : p*kind.base d < q*(kind.base d + d.H)) (h : s.No k) :
    c.accept p q o = false := by
  have hpos : 0 < c.mass := Nat.mul_pos c.rate_pos s.nonempty
  have hsep := Nat.mul_lt_mul_of_pos_right (separate (kind.base d) d.H p q k hk hr) hpos
  have hl := Nat.mul_le_mul_left q (c.large h o)
  rw [Nat.add_mul, Nat.mul_assoc p, Nat.mul_assoc q, Nat.mul_assoc q] at hsep
  rw [Nat.mul_add q] at hl
  unfold accept
  apply decide_eq_false
  omega

def test (p q : Nat) (solve : Solver kind path) := c.accept p q (solve c.target)
end Construction

/-- The source hardness premise excludes efficient decision procedures
    for a specified family of signed systems and an efficiency predicate. -/
structure GapFamily (I X : Type) (k : Nat) where
  source : I → Source X
  efficient : (I → Bool) → Prop
  hard : ∀ test, efficient test →
    (∀ i, (source i).Yes k → test i = true) →
    (∀ i, (source i).No k → test i = false) → False

variable {I : Type}

/-- The computational assumption concerns the composition of the instance
    map, the solver and the numerical comparison. -/
theorem transfer (g : GapFamily I X (precision p q d))
    (build : ∀ i, Construction (g.source i) kind path (precision p q d) d)
    (ratio : p*kind.base d < q*(kind.base d + d.H)) (solve : Solver kind path)
    (fast : g.efficient (fun i => (build i).test p q solve)) :
    ¬ Approximates p q solve := by
  intro approx
  apply g.hard _ fast
  · intro i h
    exact (build i).yes (solve _) (approx _) h
  · intro i h
    exact (build i).no (solve _) (Nat.lt_succ_self _) ratio h

def Excluded (kind : Family) (path : Bool) (p q : Nat) (d : Density := .tree) : Prop :=
  ∀ {I X : Type} (g : GapFamily I X (precision p q d))
    (build : ∀ i, Construction (g.source i) kind path (precision p q d) d)
    (solve : Solver kind path),
    g.efficient (fun i => (build i).test p q solve) → ¬ Approximates p q solve

theorem threshold (kind : Family) (path : Bool)
    (ratio : p*kind.base d < q*(kind.base d + d.H)) : Excluded kind path p q d :=
  fun g build solve fast => transfer g build ratio solve fast

theorem metricTSP (path : Bool) (h : 68*p < 69*q) : Excluded .metric path p q :=
  threshold _ _ (by change p*68 < q*69; omega)
theorem graphicTSP (path : Bool) (h : 152*p < 153*q) : Excluded .graphic path p q :=
  threshold _ _ (by change p*152 < q*153; omega)
theorem subcubicTSP (path : Bool) (h : 176*p < 177*q) : Excluded .subcubic path p q :=
  threshold _ _ (by change p*176 < q*177; omega)
theorem oneTwoTSP (path : Bool) (h : 402*p < 403*q) : Excluded .two path p q :=
  threshold _ _ (by change p*402 < q*403; omega)
theorem subcubicOneTwoTSP (path : Bool) (h : 410*p < 411*q) :
    Excluded .twoSubcubic path p q :=
  threshold _ _ (by change p*410 < q*411; omega)

theorem target99_98 (path : Bool) : Excluded .metric path 99 98 := metricTSP path (by decide)
theorem onePercent (path : Bool) : Excluded .metric path 101 100 := metricTSP path (by decide)
end TSP
