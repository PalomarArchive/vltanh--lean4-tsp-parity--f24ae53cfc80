module
public import TSP.Parity.JumpGap

@[expose] public section
noncomputable section
namespace Fixture
open Journey UnitNet
variable {X E : Type} [DecidableEq X] [DecidableEq E] [Fintype E]
  {N : Net X E} {x y : X} {f : E → ℕ} {S : Finset X} {d : X → X → ℕ} {b : ℕ}

def Graphic (d : X → X → ℕ) :=
  ∀ x y, x ≠ y → ∃ z, d x z = 1 ∧ d x y = 1 + d z y

def First (d : X → X → ℕ) (x y : X) (l : ℕ) :=
  x ≠ y → ∃ z, d x z ≤ 1 ∧ 1 + d z y ≤ l

theorem first (unit : ∀ i, N.w i = 1) (sh : Shortest N d) (w : Walk N x y f S) :
    First d x y (spend N f) ∧ First d y x (spend N f) := by
  have md := metric_of_shortest sh
  have cat {x y z : X} {a b : ℕ} (h : First d x y a) (g : First d y z b)
      (le : d y z ≤ b) : First d x z (a+b) := by
    intro ne
    by_cases e : x = y
    · subst x
      obtain ⟨i,t,u⟩ := g ne
      exact ⟨i,t,u.trans (Nat.le_add_left _ _)⟩
    obtain ⟨i,t,u⟩ := h e
    have := md.2.2 i y z
    exact ⟨i,t,by omega⟩
  induction w with
  | stay => exact ⟨fun n => (n rfl).elim,fun n => (n rfl).elim⟩
  | edge e =>
    have a := sh.2 _ _ _ _ (.edge e)
    rw [spend_unit,unit] at a ⊢
    exact ⟨fun _ => ⟨_,a,by rw [(md.1 _ _).mpr rfl]⟩,
      fun _ => ⟨_,(md.2.1 _ _).trans_le a,by rw [(md.1 _ _).mpr rfl]⟩⟩
  | rev _ ih => exact ih.symm
  | @cat _ _ _ g _ _ _ a b u v =>
    rw [spend_add]
    exact ⟨cat u.1 v.1 (sh.2 _ _ _ _ b),by rw [add_comm];exact cat v.2 u.2 (sh.2 _ _ _ _ a.rev)⟩

theorem graphic (unit : ∀ i, N.w i = 1) (sh : Shortest N d) : Graphic d := by
  intro x y ne
  obtain ⟨f,S,w,c⟩ := sh.1 x y
  obtain ⟨z,t,u⟩ := (first unit sh w).1 ne
  have := (metric_of_shortest sh).2.2 x z y
  exact ⟨z,by omega,by omega⟩

theorem single_edge (w : Walk N x y f S) (c : spend N f = 1) : Adj N x y := by
  induction w with
  | stay => simp [spend] at c
  | edge e => exact ⟨e,.inl ⟨rfl,rfl⟩⟩
  | rev _ ih =>
    obtain ⟨e,a⟩ := ih c
    exact ⟨e,by tauto⟩
  | @cat _ _ _ g _ _ _ a b u v =>
    rw [spend_add] at c
    by_cases p : spend N g = 0
    · rw [no_free a p];exact v (by omega)
    rw [← no_free b (by omega)];exact u (by omega)

theorem degree_graphic (sh : Shortest N d) (cap : ∀ x, deg N (fun _ => 1) x ≤ b) :
    Degree d 1 b := by
  intro x
  obtain ⟨A,h,t⟩ := neighbors N x
  refine ⟨A,h.trans (cap x),fun y a => ?_⟩
  obtain ⟨_,_,w,e⟩ := sh.1 x y
  exact t y (single_edge w (e.trans a))
end Fixture
