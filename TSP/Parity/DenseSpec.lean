module
public import TSP.Parity.Spec

@[expose] public section
noncomputable section
open Finset
namespace Dense.Draw

abbrev Stub (width k : ℕ) := Fin k × Fin width
abbrev Bank (width k : ℕ) := Stub width k → Bool
abbrev Pairing (width k : ℕ) := Equiv.Perm (Stub width k)
variable {width k : ℕ}

def agrees (π : Pairing width k) (s t : Bank width k) := ∀ e, s e = t (π e)
def support (s : Bank width k) := univ.filter fun e => s e
def weight (s : Bank width k) := (support s).card

open scoped Classical in
/-- Count a boundary pair once, independently of its internal completions. -/
def classSet (P : Bank width k → Bank width k → Prop) (j : ℕ) :=
  univ.filter fun a : Bank width k × Bank width k => weight a.1 = j ∧ weight a.2 = j ∧ P a.1 a.2

/-- The class inequality uses the same parameter on both banks. -/
def Rate (P : Bank width k → Bank width k → Prop) : Prop :=
  (classSet P 0).card = 0 ∧
  ∀ j : ℕ, 0 < j → 2*j ≤ width*k →
    ∀ x : ℝ, 0 < x → x ≤ 1 → x^2 * (↑(width*k : ℕ) - j : ℝ) = j →
      (classSet P j).card * (x^2)^j ≤
        x^2 * ((1-x^2/100000)^2 * (1+x^2)^width)^k

def Avoids (π : Pairing width k) (P : Bank width k → Bank width k → Prop) : Prop :=
  ∀ s t, agrees π s t → 2 * weight s ≤ width*k → ¬P s t

def degree (s : Bank width k) (i : Fin k) := (univ.filter fun j => s (i,j)).card

/-- A nonempty set of matching edges with no group of degree one. -/
def Island (π : Pairing width k) (a : Bank width k × Bank width k) : Prop :=
  agrees π a.1 a.2 ∧ 0 < weight a.1 ∧
    (∀ i, degree a.1 i ≠ 1) ∧ ∀ i, degree a.2 i ≠ 1

def Thin (π : Pairing width k) (B : ℕ) : Prop :=
  ∀ P : Finset (Bank width k × Bank width k), (∀ a ∈ P, Island π a) →
    (P : Set (Bank width k × Bank width k)).PairwiseDisjoint (fun a => support a.1) → B * P.card ≤ k

end Dense.Draw

namespace Dense

abbrev Stub (k : ℕ) := Fin k × Fin 17052
abbrev Bank (k : ℕ) := Stub k → Bool
abbrev Pairing (k : ℕ) := Equiv.Perm (Stub k)
variable {k : ℕ}

def agrees (π : Pairing k) (s t : Bank k) := ∀ e, s e = t (π e)
def support (s : Bank k) := univ.filter fun e => s e
def weight (s : Bank k) := (support s).card

abbrev classSet (P : Bank k → Bank k → Prop) := Draw.classSet (width:=17052) P
abbrev Rate (P : Bank k → Bank k → Prop) := Draw.Rate (width:=17052) P
abbrev Avoids (π : Pairing k) := Draw.Avoids (width:=17052) π

def degree (s : Bank k) (i : Fin k) := (univ.filter fun j => s (i,j)).card

/-- A nonempty set of matching edges with no group of degree one. -/
def Island (π : Pairing k) (a : Bank k × Bank k) : Prop :=
  agrees π a.1 a.2 ∧ 0 < weight a.1 ∧
    (∀ i, degree a.1 i ≠ 1) ∧ ∀ i, degree a.2 i ≠ 1

def Thin (π : Pairing k) (B : ℕ) : Prop :=
  ∀ P : Finset (Bank k × Bank k), (∀ a ∈ P, Island π a) →
    (P : Set (Bank k × Bank k)).PairwiseDisjoint (fun a => support a.1) → B * P.card ≤ k

end Dense
