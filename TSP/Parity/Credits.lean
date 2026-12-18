module
public import TSP.Parity.Projected

@[expose] public section
noncomputable section
namespace Fixture
open Finset Journey
set_option maxHeartbeats 1500000
variable {X E : Type} {G : Net X E} {f : E → ℕ}

def Joined (G : Net X E) (f : E → ℕ) :=
  ∀ z, Stable G f z → ∀ x y, z x = z y

def Paid (G : Net X E) (f : E → ℕ) (v : X) (p : X → ℕ) :=
  ∀ z, Stable G f z → z v = false → (∀ x, 0 < p x → z x = false) → ∀ x, z x = false

variable [Fintype X] [DecidableEq X]
theorem credits (G : Net X E) (f : E → ℕ) (v : X) (D : Finset E)
    (ok : ∀ z, Stable G f z → (∀ e ∈ D, z (G.a e) = z (G.b e)) → z v = false →
      ∀ x, z x = false) :
    ∃ p, Paid G f v p ∧ (∑ x, p x) ≤ D.card := by
  classical
  let good (z : X → Bool) (p : X → ℕ) (S : Finset E) :=
    Stable G f z ∧ z v = false ∧ (∀ x, 0 < p x → z x = false) ∧ ∀ i ∈ S, z (G.a i) = z (G.b i)
  suffices ∀ S : Finset E, ∀ p : X → ℕ, (∀ z, good z p S → ∀ x, z x = false) →
      ∃ q, Paid G f v q ∧ (∑ x, q x) ≤ (∑ x, p x) + S.card by
    simpa using this D 0 (fun z a => ok z a.1 a.2.2.2 a.2.1)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro p h
    exact ⟨p,fun z a b c => h z ⟨a,b,c,by simp⟩,by simp⟩
  | @insert e S free ih =>
    intro p h
    have meet : ∃ x, ∀ z, good z p S → z x = false → ∀ y, z y = false := by
      by_cases a : ∃ z, good z p S ∧ z (G.a e) = true
      · obtain ⟨u,hu,ua⟩ := a
        refine ⟨G.a e,fun z hz m => h z ⟨hz.1,hz.2.1,hz.2.2.1,?_⟩⟩
        intro i hi
        rcases mem_insert.mp hi with rfl|b
        · rw [m]
          by_contra! n
          have y : z (G.b i) = true := by cases t : z (G.b i) <;> simp_all only
          have bad : good (fun x => u x || z x) p (insert i S) := by
            refine ⟨fun j t => by simp only [hu.1 j t,hz.1 j t],by simp [hu.2.1,hz.2.1],
              fun j t => by simp [hu.2.2.1 j t,hz.2.2.1 j t],?_⟩
            intro j hj
            rcases mem_insert.mp hj with rfl|b
            · simp [ua,y]
            simp only [hu.2.2.2 j b,hz.2.2.2 j b]
          have := h _ bad (G.a i)
          simp [ua] at this
        exact hz.2.2.2 _ b
      refine ⟨G.b e,fun z hz m => h z ⟨hz.1,hz.2.1,hz.2.2.1,?_⟩⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|b
      · rw [m]
        have u : z (G.a i) ≠ true := fun t => a ⟨z,hz,t⟩
        simpa using u
      exact hz.2.2.2 _ b
    obtain ⟨x,hx⟩ := meet
    let q (u : X) := p u + if u = x then 1 else 0
    obtain ⟨r,j,w⟩ := ih q (fun z a => hx z ⟨a.1,a.2.1,
      fun y t => a.2.2.1 _ (t.trans_le (Nat.le_add_right _ _)),a.2.2.2⟩
        (a.2.2.1 x (by simp [q])))
    refine ⟨r,j,?_⟩
    simp [q,sum_add_distrib] at w
    rw [card_insert_of_notMem free];omega

variable [Fintype E]
omit [Fintype X] in
theorem incident (G : Net X E) (f : E → ℕ) (x : X) (h : UnitNet.deg G f x = 0) :
    Stable G f (fun v => decide (v = x)) := by
  intro e pos
  have a := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    (show (∑ i, f i * (UnitNet.pt (G.a i) x + UnitNet.pt (G.b i) x)) = 0 from h) e (mem_univ _)
  simp [pos.ne',UnitNet.pt] at a
  simp [a.1,a.2]

omit [Fintype X] in
theorem isolated {v : X} {p : X → ℕ} (paid : Paid G f v p) (x : X) (ne : x ≠ v)
    (zero : UnitNet.deg G f x = 0) : 0 < p x := by
  by_contra! a
  have b := paid _ (incident _ _ _ zero) (decide_eq_false (Ne.symm ne))
    (fun y hy => decide_eq_false (fun eq => (not_lt.mpr a) (eq ▸ hy))) x
  simp at b
end Fixture
