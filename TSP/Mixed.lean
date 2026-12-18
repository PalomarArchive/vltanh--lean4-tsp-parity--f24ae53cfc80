module

public import TSP.Assembly

@[expose] public section

namespace TSP.Mixed

/-- Each checker corresponds to a block vertex and each equation uses three ports. -/
def represents (d : Density) (a b : Nat) : Prop :=
  d.A * (4*a + 6*b) = d.H * (3*(13*a + 20*b))

theorem densities :
    represents .mixture 7 2 ∧ represents .weighted 46 13 ∧ represents .dense 499 141 := by
  unfold represents
  decide +kernel

theorem checker_count {d : Density} {a b m J groups : Nat}
    (ratio : represents d a b) (nonempty : 0 < 4*a + 6*b)
    (vertices : J = groups*(13*a + 20*b)) (ports : 3*m = groups*(4*a + 6*b)) :
    d.H*J = d.A*m := by
  apply Nat.eq_of_mul_eq_mul_left nonempty
  calc
    (4*a + 6*b) * (d.H*J) = d.H * ((3*m) * (13*a + 20*b)) := by
      rw [ports, vertices]
      ac_rfl
    _ = d.H * (3*(13*a + 20*b)) * m := by ac_rfl
    _ = (4*a + 6*b) * (d.A*m) := by rw [← ratio]; ac_rfl

/-- **Proposition** (`prop:transfer`). For a supplied realization, a sufficiently
    cheap order decides the signed XOR promise by a single cost comparison. -/
theorem transfer (d : Density) (f : Family) (path : Bool) (p q : Nat)
    (ratio : p * f.base d < q * (f.base d + d.H)) {X : Type} (s : Source X)
    (g : Realization s f path (precision p q d) d) (o : Tour g.target)
    (approx : ∀ u : Tour g.target, q * o.cost ≤ p * u.cost) :
    (s.Yes (precision p q d) → g.accept p q o = true) ∧
    (s.No (precision p q d) → g.accept p q o = false) :=
  ⟨g.compile.yes o approx, g.compile.no o (Nat.lt_succ_self _) ratio⟩

/-- The ratio of the no and yes baselines is (D + H)/D. -/
def limit (d : Density) (f : Family) (p q : Nat) : Prop :=
  0 < f.base d ∧ q * (f.base d + d.H) = p * f.base d

theorem limits :
    limit .star .metric 81 80 ∧ limit .star .graphic 181 180 ∧
    limit .star .subcubic 209 208 ∧ limit .star .two 403 402 ∧
    limit .star .twoSubcubic 411 410 ∧
    limit .tree .metric 69 68 ∧ limit .tree .graphic 153 152 ∧
    limit .tree .subcubic 177 176 ∧
    limit .mixture .metric 1359 1339 ∧ limit .mixture .graphic 3011 2991 ∧
    limit .mixture .subcubic 871 866 ∧
    limit .weighted .metric 8901 8770 ∧ limit .weighted .graphic 19721 19590 ∧
    limit .weighted .subcubic 22819 22688 ∧
    limit .dense .metric 96552 95131 ∧ limit .dense .graphic 30560 30357 ∧
    limit .dense .subcubic 247525 246104 := by
  unfold limit
  decide +kernel

variable {p q : Nat}

theorem metric (path : Bool) (h : 95131*p < 96552*q) : Excluded .metric path p q .dense :=
  threshold _ _ (by change p*190262 < q*193104; omega)

theorem graphic (path : Bool) (h : 30357*p < 30560*q) : Excluded .graphic path p q .dense :=
  threshold _ _ (by change p*424998 < q*427840; omega)

theorem subcubic (path : Bool) (h : 246104*p < 247525*q) : Excluded .subcubic path p q .dense :=
  threshold _ _ (by change p*492208 < q*495050; omega)

end TSP.Mixed
