module
public import TSP.Parity.Spec

@[expose] public section
noncomputable section
open Finset
namespace Dense

abbrev Stub (k : ℕ) := Fin k × Fin 17052
abbrev Bank (k : ℕ) := Stub k → Bool
abbrev Pairing (k : ℕ) := Equiv.Perm (Stub k)
variable {k : ℕ}

def agrees (π : Pairing k) (s t : Bank k) := ∀ e, s e = t (π e)
def support (s : Bank k) := univ.filter fun e => s e
def weight (s : Bank k) := (support s).card

open scoped Classical in
/-- Count a boundary pair once, independently of its internal completions. -/
def classSet (P : Bank k → Bank k → Prop) (j : ℕ) :=
  univ.filter fun a : Bank k × Bank k => weight a.1 = j ∧ weight a.2 = j ∧ P a.1 a.2

/-- The class inequality uses the same parameter on both banks. -/
def Rate (P : Bank k → Bank k → Prop) : Prop :=
  (classSet P 0).card = 0 ∧
  ∀ j : ℕ, 0 < j → 2*j ≤ 17052*k →
    ∀ x : ℝ, 0 < x → x ≤ 1 → x^2 * (↑(17052*k : ℕ) - j : ℝ) = j →
      (classSet P j).card * (x^2)^j ≤
        x^2 * ((1-x^2/100000)^2 * (1+x^2)^17052)^k

def Avoids (π : Pairing k) (P : Bank k → Bank k → Prop) : Prop :=
  ∀ s t, agrees π s t → 2 * weight s ≤ 17052*k → ¬P s t

def degree (s : Bank k) (i : Fin k) := (univ.filter fun j => s (i,j)).card

/-- A nonempty set of matching edges with no group of degree one. -/
def Island (π : Pairing k) (a : Bank k × Bank k) : Prop :=
  agrees π a.1 a.2 ∧ 0 < weight a.1 ∧
    (∀ i, degree a.1 i ≠ 1) ∧ ∀ i, degree a.2 i ≠ 1

def Thin (π : Pairing k) (B : ℕ) : Prop :=
  ∀ P : Finset (Bank k × Bank k), (∀ a ∈ P, Island π a) →
    (P : Set (Bank k × Bank k)).PairwiseDisjoint (fun a => support a.1) → B * P.card ≤ k

end Dense
