module

public import TSP.Local

@[expose] public section

/-! Majority decoding (§8 and §13), with explicit variable names, signs,
    occurrence multiplicity and the meaning of a violated ternary equation. -/
namespace TSP

variable {X Y : Type}

def total (f : X → Nat) (xs : List X) := (xs.map f).sum

@[simp] theorem total_nil (f : X → Nat) : total f [] = 0 := rfl
@[simp] theorem total_cons (f : X → Nat) (x : X) (xs : List X) :
    total f (x :: xs) = f x + total f xs := by simp [total]

theorem total_append (f : X → Nat) (xs ys : List X) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs <;> simp [*, Nat.add_assoc]

theorem total_perm (f : X → Nat) {xs ys : List X} (p : xs.Perm ys) :
    total f xs = total f ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [total_cons]; omega
  | trans _ _ ih jk => exact ih.trans jk

theorem total_map (f : Y → Nat) (g : X → Y) (xs : List X) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs <;> simp [*]

theorem total_flat (f : Y → Nat) (g : X → List Y) (xs : List X) :
    total f (xs.flatMap g) = total (fun x => total f (g x)) xs := by
  induction xs <;> simp [total_append, *]

theorem total_mono {f g : X → Nat} (xs : List X)
    (h : ∀ x ∈ xs, f x ≤ g x) : total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [total_cons, total_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

structure Port where
  positive : Bool
  selected : Bool

def signed (positive value : Bool) := if positive then value else !value
def Port.norm (p : Port) := signed p.positive p.selected
def Port.loss (value : Bool) (p : Port) : Nat := if p.norm = value then 0 else 1

def minority (ps : List Port) :=
  min (total (Port.loss true) ps) (total (Port.loss false) ps)

def majority (ps : List Port) : Bool :=
  decide (total (Port.loss true) ps ≤ total (Port.loss false) ps)

theorem majority_exact (ps : List Port) :
    total (Port.loss (majority ps)) ps = minority ps := by
  unfold majority minority
  by_cases h : total (Port.loss true) ps ≤ total (Port.loss false) ps
  · simp [h, Nat.min_eq_left h]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_ge h)]

structure Lit (X : Type) where
  name : X
  port : Port

def Lit.before (l : Lit X) := l.port.selected
def Lit.after (σ : X → Bool) (l : Lit X) := signed l.port.positive (σ l.name)
def Lit.change (σ : X → Bool) (l : Lit X) : Nat :=
  if l.before = l.after σ then 0 else 1

theorem sign_cost (σ : X → Bool) (x : X) (p : Port) :
    Lit.change σ ⟨x,p⟩ = Port.loss (σ x) p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> cases h : σ x <;>
    simp [Lit.change, Lit.before, Lit.after, Port.loss, Port.norm, signed, h]

structure Clause (X : Type) where
  a : Lit X
  b : Lit X
  c : Lit X

def Clause.slots (e : Clause X) := [e.a, e.b, e.c]
def Clause.active (v : Lit X → Bool) (e : Clause X) : Nat :=
  (v e.a).toNat + (v e.b).toNat + (v e.c).toNat

def Clause.bad (v : Lit X → Bool) (e : Clause X) : Nat :=
  if e.active v % 2 = 0 then 1 else 0

theorem clause_bound (σ : X → Bool) (e : Clause X) :
    e.bad (Lit.after σ) ≤ e.bad Lit.before + total (Lit.change σ) e.slots := by
  simp only [Clause.bad, Clause.active, Clause.slots, total_cons, total_nil, Lit.change]
  by_cases h : e.a.before = e.a.after σ
  · by_cases j : e.b.before = e.b.after σ
    · by_cases k : e.c.before = e.c.after σ
      · simp [h, j, k]; exact Nat.le_refl _
      · simp only [ite_eq_right k]; by_cases hv : ((e.a.after σ).toNat + (e.b.after σ).toNat + (e.c.after σ).toNat) % 2 = 0 <;> simp only [hv, ite_true, ite_false] <;> omega
    · simp only [ite_eq_right j]; by_cases hv : ((e.a.after σ).toNat + (e.b.after σ).toNat + (e.c.after σ).toNat) % 2 = 0 <;> simp only [hv, ite_true, ite_false] <;> omega
  · simp only [ite_eq_right h]; by_cases hv : ((e.a.after σ).toNat + (e.b.after σ).toNat + (e.c.after σ).toNat) % 2 = 0 <;> simp only [hv, ite_true, ite_false] <;> omega

/-- Occurrences are matched bijectively up to reordering. In particular,
    duplicate clauses cannot share a port without a copy in the port list. -/
structure Wiring (X : Type) where
  vars : List X
  ports : X → List Port
  eqs : List (Clause X)
  incidence : (eqs.flatMap Clause.slots).Perm
    (vars.flatMap fun x => (ports x).map (fun p => (⟨x,p⟩ : Lit X)))

namespace Wiring
def decode (w : Wiring X) (x : X) := majority (w.ports x)
def rawBad (w : Wiring X) := total (Clause.bad Lit.before) w.eqs
def violations (w : Wiring X) (σ : X → Bool) := total (Clause.bad (Lit.after σ)) w.eqs
def errors (w : Wiring X) := total (fun x => minority (w.ports x)) w.vars

theorem exact_errors (w : Wiring X) :
    total (Lit.change w.decode) (w.eqs.flatMap Clause.slots) = w.errors := by
  rw [total_perm _ w.incidence, total_flat]
  simp only [total_map, sign_cost, decode, majority_exact, errors]

theorem decode_bound (w : Wiring X) :
    w.violations w.decode ≤ w.rawBad + w.errors := by
  rw [← w.exact_errors]
  unfold violations rawBad
  generalize w.eqs = es
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [total_cons, total_cons, List.flatMap_cons, total_append]
    have := clause_bound w.decode e
    omega

/-- Both amplifier constructions enter here. The inequality is needed
    only at the actual rail labels read from the candidate solution. -/
theorem sound (w : Wiring X) (mixed : X → Nat)
    (amp : ∀ x ∈ w.vars, minority (w.ports x) ≤ mixed x) :
    w.violations w.decode ≤ w.rawBad + total mixed w.vars :=
  Nat.le_trans w.decode_bound (Nat.add_le_add_left (total_mono w.vars amp) _)

theorem jump_bound (w : Wiring X) (mixed : X → Nat) (q dc de ds : Nat)
    (amp : ∀ x ∈ w.vars, minority (w.ports x) ≤ mixed x)
    (check : total mixed w.vars ≤ dc) (eq : w.rawBad ≤ de + ds)
    (deficit : dc + de + ds ≤ 2*q) : w.violations w.decode ≤ 2*q := by
  have := w.sound mixed amp
  omega
end Wiring
end TSP
