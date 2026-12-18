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

inductive Model where | star | clique | cubic
  deriving DecidableEq, Repr

def Model.checkBase : Model → Nat | .cubic => 16 | _ => 6
def Model.eqBase : Model → Nat | .star => 8 | .clique => 10 | .cubic => 16
def Model.den : Model → Nat | .star => 68 | .clique => 152 | .cubic => 176
def Model.lift : Model → Nat | .clique => 82 | _ => 0

/-- The internal variable counts arms (S) or unit internal edges (K and cubic).
    Credits are in half-units. -/
structure Row (r : Model) where
  e : Equation
  edges : Nat
  degree : match r with
    | .star => 6 ≤ edges + e.h + 2 * e.a
    | .clique => 6 + e.s % 2 ≤ 2 * edges + e.h + 2 * e.a
    | .cubic => 12 ≤ 2 * edges + e.h + 2 * e.a + e.s

def Row.charge {r : Model} (z : Row r) : Nat :=
  match r with
  | .star => z.edges + z.e.h + 2*z.e.s + 4*z.e.a
  | .clique => 2*z.edges + z.e.h + 3*z.e.s + 4*z.e.a
  | .cubic => 2*z.edges + z.e.h + 4*z.e.a + (if z.e.s = 1 then 5 else 8)

theorem Row.penalty {r : Model} (z : Row r) :
    r.eqBase + 2*z.e.bad ≤ z.charge := by
  cases r with
  | star => exact z.e.star z.edges z.degree
  | clique => exact z.e.clique z.edges z.degree
  | cubic => exact z.e.subcubic z.edges z.degree

/-- Lists and local facts to extract after the graph projection.
    Two standard checker lists can use Checker.penalty directly. -/
structure Ledger (r : Model) (w : Wiring X) (Y : Type) where
  groups : X → List Y
  checkCost : Y → Nat
  mix : Y → Nat
  localCost : ∀ c, r.checkBase + 2 * mix c ≤ checkCost c
  amp : ∀ x ∈ w.vars, minority (w.ports x) ≤ total mix (groups x)
  count : (w.vars.flatMap groups).length = 10 * w.eqs.length
  rows : List (Row r)
  active : rows.map (fun z => z.e.h) = w.eqs.map (Clause.active Lit.before)

namespace Ledger
variable {r : Model} {w : Wiring X}

def bill (l : Ledger r w Y) :=
  total l.checkCost (w.vars.flatMap l.groups) + total Row.charge l.rows +
    r.lift * w.eqs.length

theorem sound (l : Ledger r w Y) :
    r.den * w.eqs.length + 2 * w.violations w.decode ≤ l.bill := by
  have hc := total_penalty (w.vars.flatMap l.groups) l.checkCost l.mix r.checkBase l.localCost
  rw [l.count, total_flat] at hc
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
  unfold bill
  cases r <;> simp only [Model.den, Model.lift, Model.eqBase, Model.checkBase] at * <;> omega

/-- Incorporate subdivision loss or the constant path adjustment only once. -/
theorem project (l : Ledger r w Y) (q paid loss : Nat)
    (h : q * l.bill ≤ paid + loss) :
    q * (r.den * w.eqs.length + 2 * w.violations w.decode) ≤ paid + loss :=
  Nat.le_trans (Nat.mul_le_mul_left q l.sound) h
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
