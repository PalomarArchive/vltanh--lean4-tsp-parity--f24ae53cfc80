module

public import TSP.Problem
public import TSP.Budget

@[expose] public section

/-! The approximation-to-decision step. This file does not postulate the
existence of a compiler from SAT or of a graph construction. Its inputs
are explicit witnesses, with costs in integer units throughout. -/
namespace TSP
variable {kind : Family} {path : Bool} {X : Type} {k p q : Nat}

/-- The two ways in which a candidate tour can be billed. -/
inductive Evidence (w : Wiring X) (D charge : Nat) : Prop where
  | ledger {r : Model} {Y : Type} (l : Ledger r w Y)
      (base : D = r.den) (paid : l.bill ≤ charge)
  | jumps (mixed : X → Nat) (j dc de ds v : Nat)
      (amp : ∀ x ∈ w.vars, minority (w.ports x) ≤ mixed x)
      (check : total mixed w.vars ≤ dc) (eq : w.rawBad ≤ de + ds)
      (deficit : dc + de + ds ≤ 2*j) (base : D*w.eqs.length = 4*v)
      (paid : 4*(v+j) ≤ charge)

theorem Evidence.lower {w : Wiring X} {D charge : Nat} (h : Evidence w D charge) :
    D*w.eqs.length + 2*w.violations w.decode ≤ charge := by
  cases h with
  | ledger l base paid => rw [base]; exact Nat.le_trans l.sound paid
  | jumps mixed j dc de ds v a b c d e f =>
    exact Nat.le_trans (jump_score w mixed j dc de ds v D a b c d e) f

/-- A readout remembers the original signed formula even though rail
    selection may differ for each tour. -/
structure Readout (s : Source X) (D : Nat) where
  w : Wiring X
  size : w.eqs.length = s.m
  same : ∀ σ, w.violations σ = s.unsat σ
  charge : Nat
  paid : Evidence w D charge

theorem Readout.sound {s : Source X} {D : Nat} (z : Readout s D) :
    D*s.m + 2*s.unsat z.w.decode ≤ z.charge := by
  have h := z.paid.lower
  rw [z.size, z.same] at h
  exact h

/-- For a fixed accuracy k the construction must supply this data.
    rate clears graph lengths, and units multiplies a tour length by
    two (half-units) or four (jump accounting). A residual budget of
    rate*m/k is allowed on either side. -/
structure Construction (s : Source X) (kind : Family) (path : Bool) (k : Nat) where
  target : Target kind path
  rate : Nat
  units : Nat
  rate_pos : 0 < rate
  units_pos : 0 < units
  encode : ∀ σ, ∃ tour : Tour target,
    k * (units * tour.cost) ≤ k * (rate * (kind.D*s.m + 42*s.unsat σ)) + rate*s.m
  extract : Tour target → Readout s kind.D
  project : ∀ tour, k * (rate * (extract tour).charge) ≤
    k * (units * tour.cost) + rate*s.m

def precision (p q : Nat) := 2*p + 2*q + 1

theorem separate (D p q k : Nat) (hk : 2*p + 2*q < k)
    (ratio : p*D < q*(D+1)) :
    p*(k*D+2) + 2*q < q*(k*(D+1)) := by
  have hm := Nat.mul_le_mul_left k (show p*D + 1 ≤ q*(D+1) by omega)
  rw [Nat.mul_add, Nat.mul_one] at hm
  rw [Nat.mul_add p, Nat.mul_comm p 2, Nat.mul_left_comm p k, Nat.mul_left_comm q k]
  omega

namespace Construction
variable {s : Source X} (c : Construction s kind path k)

def mass := c.rate * s.m
def price (t : Tour c.target) := k * (c.units * t.cost)

theorem small (h : s.Yes k) : ∃ t, c.price t ≤ (k*kind.D + 2)*c.mass := by
  obtain ⟨σ,hσ⟩ := h
  obtain ⟨t,ht⟩ := c.encode σ
  refine ⟨t, Nat.le_trans ht ?_⟩
  have hl := Nat.mul_le_mul_left c.rate hσ
  unfold mass
  rw [Nat.mul_add c.rate, Nat.mul_add k, Nat.add_mul]
  have h1 : k*(c.rate*(kind.D*s.m)) = k*kind.D*(c.rate*s.m) := by ac_rfl
  have h2 : k*(c.rate*(42*s.unsat σ)) = c.rate*(42*k*s.unsat σ) := by ac_rfl
  rw [h1, h2]
  omega

theorem large (h : s.No k) (t : Tour c.target) :
    k*(kind.D+1)*c.mass ≤ c.price t + 2*c.mass := by
  let z := c.extract t
  have he := Nat.le_trans (Nat.mul_le_mul_left k (Nat.mul_le_mul_left c.rate z.sound))
    (c.project t)
  have hσ := h z.w.decode
  have h0 : k*s.m ≤ k*(2*s.unsat z.w.decode)+s.m := by
    rw [Nat.mul_assoc 21, Nat.mul_assoc 42] at hσ
    rw [← Nat.mul_assoc k, Nat.mul_comm k 2, Nat.mul_assoc 2]
    omega
  have hl := Nat.mul_le_mul_left c.rate h0
  rw [Nat.mul_add c.rate] at hl
  rw [Nat.mul_add c.rate, Nat.mul_add k] at he
  unfold mass price
  rw [Nat.mul_add k, Nat.mul_one, Nat.add_mul]
  have h1 : k*kind.D*(c.rate*s.m) = k*(c.rate*(kind.D*s.m)) := by ac_rfl
  rw [h1]
  rw [Nat.mul_left_comm c.rate k] at hl
  rw [Nat.mul_left_comm c.rate k (2*s.unsat z.w.decode)] at hl
  omega

def accept (p q : Nat) (solve : Solver kind path) : Bool :=
  decide (q * c.price (solve c.target) ≤ p * ((k*kind.D+2)*c.mass))

theorem yes (solve : Solver kind path) (approx : Approximates p q solve)
    (h : s.Yes k) : c.accept p q solve = true := by
  obtain ⟨t,ht⟩ := c.small h
  have bound : q * c.price (solve c.target) ≤ p * c.price t := by
    unfold price
    rw [Nat.mul_left_comm q k, Nat.mul_left_comm p k, Nat.mul_left_comm q c.units,
        Nat.mul_left_comm p c.units]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (approx c.target t))
  exact decide_eq_true (Nat.le_trans bound (Nat.mul_le_mul_left p ht))

theorem no (solve : Solver kind path) (hk : 2*p + 2*q < k)
    (hr : p*kind.D < q*(kind.D+1)) (h : s.No k) :
    c.accept p q solve = false := by
  have hpos : 0 < c.mass := Nat.mul_pos c.rate_pos s.nonempty
  have hsep := Nat.mul_lt_mul_of_pos_right (separate kind.D p q k hk hr) hpos
  have hl := Nat.mul_le_mul_left q (c.large h (solve c.target))
  rw [Nat.add_mul, Nat.mul_assoc p, Nat.mul_assoc q,
    Nat.mul_comm 2 q, Nat.mul_assoc q 2] at hsep
  rw [Nat.mul_add q] at hl
  unfold accept
  apply decide_eq_false
  omega

end Construction

/-- Formal interface to the external complexity theorem. Efficient is a
    class of decision procedures on source inputs. No complexity postulate is
    introduced in the Lean environment. -/
structure GapFamily (I X : Type) (k : Nat) where
  source : I → Source X
  efficient : (I → Bool) → Prop
  hard : ∀ test, efficient test →
    (∀ i, (source i).Yes k → test i = true) →
    (∀ i, (source i).No k → test i = false) → False

variable {I : Type}

/-- The computational obligation is closure under the actual instance
    map, executing the candidate solver, and comparing its tour cost. -/
theorem transfer (g : GapFamily I X (precision p q))
    (build : ∀ i, Construction (g.source i) kind path (precision p q))
    (ratio : p*kind.D < q*(kind.D+1)) (solve : Solver kind path)
    (fast : g.efficient (fun i => (build i).accept p q solve)) :
    ¬ Approximates p q solve := by
  intro approx
  apply g.hard _ fast
  · intro i h
    exact (build i).yes solve approx h
  · intro i h
    exact (build i).no solve (by unfold precision; omega) ratio h

def Excluded (kind : Family) (path : Bool) (p q : Nat) : Prop :=
  ∀ {I X : Type} (g : GapFamily I X (precision p q))
    (build : ∀ i, Construction (g.source i) kind path (precision p q))
    (solve : Solver kind path),
    g.efficient (fun i => (build i).accept p q solve) → ¬ Approximates p q solve

theorem threshold (kind : Family) (path : Bool)
    (ratio : p*kind.D < q*(kind.D+1)) : Excluded kind path p q :=
  fun g build solve fast => transfer g build ratio solve fast

theorem metricTSP (path : Bool) (h : 68*p < 69*q) : Excluded .metric path p q :=
  threshold _ _ (by simp only [Family.D]; omega)
theorem graphicTSP (path : Bool) (h : 152*p < 153*q) : Excluded .graphic path p q :=
  threshold _ _ (by simp only [Family.D]; omega)
theorem subcubicTSP (path : Bool) (h : 176*p < 177*q) : Excluded .subcubic path p q :=
  threshold _ _ (by simp only [Family.D]; omega)
theorem oneTwoTSP (path : Bool) (h : 402*p < 403*q) : Excluded .two path p q :=
  threshold _ _ (by simp only [Family.D]; omega)
theorem subcubicOneTwoTSP (path : Bool) (h : 410*p < 411*q) :
    Excluded .twoSubcubic path p q :=
  threshold _ _ (by simp only [Family.D]; omega)

theorem target99_98 (path : Bool) : Excluded .metric path 99 98 := metricTSP path (by decide)
theorem onePercent (path : Bool) : Excluded .metric path 101 100 := metricTSP path (by decide)
end TSP
