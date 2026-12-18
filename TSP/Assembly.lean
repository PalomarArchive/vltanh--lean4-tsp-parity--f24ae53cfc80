module

public import TSP.Completeness

@[expose] public section

/-! Link a trace for each assignment and a projected ledger for each tour
to the approximation-to-decision theorem. The hypotheses refer to the
two graph directions separately. -/
namespace TSP
variable {X : Type} {f : Family} {path : Bool} {k : Nat} {s : Source X}

variable {d : Density}

def Realization.compile (r : Realization s f path k d) : Construction s f path k d where
  target := r.target
  rate := r.rate
  units := r.units
  rate_pos := r.rate_pos
  units_pos := r.units_pos
  encode σ := ⟨r.route σ, (r.trace σ).scaled _ _ _ _ (r.smallComponents σ) (r.realize σ)⟩
  extract := r.read
  project := r.project

theorem reduction {I : Type} {p q : Nat}
    (g : GapFamily I X (precision p q d))
    (graphs : ∀ i, Realization (g.source i) f path (precision p q d) d)
    (ratio : p*f.base d < q*(f.base d + d.H))
    (solve : Solver f path)
    (fast : g.efficient (fun i => (graphs i).compile.test p q solve)) :
    ¬ Approximates p q solve :=
  transfer g (fun i => (graphs i).compile) ratio solve fast
end TSP
