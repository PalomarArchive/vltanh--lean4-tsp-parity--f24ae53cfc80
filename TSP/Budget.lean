module

public import TSP.Decode

@[expose] public section

/-! Exact cost accounting. The graph-to-list interface keeps the local
hypotheses visible, including credits for isolated vertices and components. -/
namespace TSP
variable {X Y : Type}

theorem total_penalty (xs : List X) (f penalty : X → Nat) (b : Nat)
    (h : ∀ x, b + 2 * penalty x ≤ f x) :
    b * xs.length + 2 * total penalty xs ≤ total f xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Nat.mul_succ, total_cons, total_cons]
    have := h x
    omega

/-- If r deleted pairs recover a connected solution from a graph with
    c components, each pair can recover at most one lost connection. -/
theorem credit (credited components anchors restored : Nat)
    (disjoint : credited + anchors ≤ components)
    (joins : components ≤ anchors + restored) : 4 * credited ≤ 4 * restored := by
  omega

/-- Number of selected links is charged in unit costs. The even case
    allows one omitted link. This covers (w,l) = (1,3) and (3,5). -/
theorem project_path (w l paid : Nat) (odd : Bool) (len : l = w + 2)
    (used : if odd then l ≤ paid else 2*(l-1) ≤ paid) :
    (if odd then w else 2*w) + 2 ≤ paid := by
  cases odd <;> simp_all <;> omega

theorem repair_metric (links L cost w : Nat)
    (gap : L ≤ links + 1) (paid : 2 * (links * w) ≤ cost) :
    2 * (L*w) ≤ cost + 2*w := by
  have h := Nat.mul_le_mul_right w gap
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

theorem Row.penalty {r : Model} (z : Row r) :
    r.eqBase + 2*z.e.bad ≤ z.charge := by
  cases r with
  | star => exact z.e.star z.edges z.degree
  | clique => exact z.e.clique z.edges z.degree
  | cubic => exact z.e.subcubic z.edges z.degree

namespace Ledger
variable {r : Model} {w : Wiring X} {d : Density}

/-- Density converts the local checker and equation costs to the per-equation baseline. -/
theorem baseline (l : Ledger r w Y d) :
    let J := (w.vars.flatMap l.groups).length
    let m := w.eqs.length
    r.base d * m = d.H * (r.checkBase * J + r.eqBase * m + r.lift J m) := by
  dsimp only
  have hc := l.count
  cases r <;> simp only [Model.base, Model.checkBase, Model.eqBase, Model.lift,
    Nat.add_mul, Nat.mul_add, Nat.add_zero, Nat.mul_assoc,
    Nat.mul_left_comm d.H 6, Nat.mul_left_comm d.H 8, Nat.mul_left_comm d.H 2,
    Nat.mul_left_comm d.H 10, Nat.mul_left_comm d.H 16, hc] <;> omega

theorem sound (l : Ledger r w Y d) :
    r.base d * w.eqs.length + d.H * (2 * w.violations w.decode) ≤ d.H * l.bill := by
  have hc := total_penalty (w.vars.flatMap l.groups) l.checkCost l.mix r.checkBase l.localCost
  rw [total_flat] at hc
  have he := total_penalty l.rows Row.charge (fun z => z.e.bad) r.eqBase Row.penalty
  have hn := congrArg List.length l.active
  simp only [List.length_map] at hn
  let fail := fun n : Nat => if n % 2 = 0 then 1 else 0
  have hu := congrArg (total fail) l.active
  simp only [total_map] at hu
  change total (fun z : Row r => z.e.bad) l.rows = w.rawBad at hu
  rw [hn, hu] at he
  have hd := w.sound (fun x => total l.mix (l.groups x)) l.amp
  have ht := Nat.add_le_add hc he
  rw [← total_flat l.mix l.groups w.vars] at ht hd
  rw [l.baseline, ← Nat.mul_add]
  apply Nat.mul_le_mul_left
  unfold bill
  omega

/-- Incorporate subdivision loss or endpoint costs in a single allowance. -/
theorem project (l : Ledger r w Y d) (q paid loss : Nat)
    (h : q * l.bill ≤ paid + loss) :
    q * (r.base d * w.eqs.length + d.H * (2 * w.violations w.decode)) ≤ d.H * (paid + loss) := by
  apply Nat.le_trans (Nat.mul_le_mul_left q l.sound)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left d.H h
end Ledger

/-- Same score inequality for the distance-one-or-two construction.
    Here the score is four times the tour length. -/
theorem jump_score (w : Wiring X) (mixed : X → Nat) (q dc de ds vertices den : Nat)
    (amp : ∀ x ∈ w.vars, minority (w.ports x) ≤ mixed x)
    (check : total mixed w.vars ≤ dc) (eq : w.rawBad ≤ de + ds)
    (deficit : dc + de + ds ≤ 2*q) (base : den*w.eqs.length = 4*vertices) :
    den*w.eqs.length + 2*w.violations w.decode ≤ 4*(vertices+q) := by
  have := w.jump_bound mixed q dc de ds amp check eq deficit
  omega

theorem two_distance_counts (m v r : Nat) (count : 2*v = 2*(8*(12*m)+r*m)+m) :
    (r = 4 → 402*m = 4*v) ∧ (r = 6 → 410*m = 4*v) := by
  constructor <;> intro h <;> rw [h] at count <;> omega
end TSP
