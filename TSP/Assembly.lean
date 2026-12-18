module

public import TSP.Completeness

@[expose] public section

/-! Link a trace for each assignment and a projected ledger for each tour
to the approximation-to-decision theorem. The hypotheses refer to the
two graph directions separately. -/
namespace TSP
variable {X : Type} {f : Family} {path : Bool} {k : Nat} {s : Source X}

/-- This is the remaining instance construction interface in graph units.
No yes or no condition appears in the fields. -/
structure Realization (s : Source X) (f : Family) (path : Bool) (k : Nat) where
  target : Target f path
  rate : Nat
  units : Nat
  rate_pos : 0 < rate
  units_pos : 0 < units
  route : (X → Bool) → Tour target
  trace : ∀ σ, Encode.Trace f s.m (s.unsat σ)
  smallComponents : ∀ σ,
    k * (rate * (4*((trace σ).short + (trace σ).marked + (trace σ).longs.length)
      + (trace σ).bridgeLoss)) ≤ rate*s.m
  realize : ∀ σ, units*(route σ).cost ≤ rate*(trace σ).joined
  read : Tour target → Readout s f.D
  project : ∀ t, k*(rate*(read t).charge) ≤ k*(units*t.cost) + rate*s.m

def Realization.compile (r : Realization s f path k) : Construction s f path k where
  target := r.target
  rate := r.rate
  units := r.units
  rate_pos := r.rate_pos
  units_pos := r.units_pos
  encode σ := ⟨r.route σ, (r.trace σ).scaled _ _ _ _ (r.smallComponents σ) (r.realize σ)⟩
  extract := r.read
  project := r.project

theorem reduction {I : Type} {p q : Nat}
    (g : GapFamily I X (precision p q))
    (graphs : ∀ i, Realization (g.source i) f path (precision p q))
    (ratio : p*f.D < q*(f.D+1))
    (solve : Solver f path)
    (fast : g.efficient (fun i => (graphs i).compile.accept p q solve)) :
    ¬ Approximates p q solve :=
  transfer g (fun i => (graphs i).compile) ratio solve fast
end TSP
