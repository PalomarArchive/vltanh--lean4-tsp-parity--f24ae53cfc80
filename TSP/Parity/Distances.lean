module
public import TSP.Parity.Shortcut

@[expose] public section
noncomputable section
namespace Journey
open Finset
set_option maxHeartbeats 1600000
variable {X E : Type} [DecidableEq X] [DecidableEq E] [Fintype X] [Fintype E]
variable {G : Net X E} {x y : X} {f : E → ℕ} {S : Finset X} {d : X → X → ℕ}

omit [DecidableEq E] [Fintype X] in
theorem decreases (G : Net X E) (c : ℕ) (x y : X) {s t : ℕ} (h : s ≤ t) :
    distTable G c t x y ≤ distTable G c s x y := by
  induction h with
  | refl => rfl
  | @step t _ ih =>
    rw [distTable]
    exact (inf'_le _ (mem_univ none)).trans ih

omit [Fintype X] in
theorem op_lower (sh : Shortest G d) (c : ℕ) (large : ∀ x y, d x y ≤ c)
    (t : ℕ) (x y : X) : d x y ≤ distTable G c t x y := by
  have mt := metric_of_shortest sh
  induction t generalizing x with
  | zero =>
    rw [distTable];split
    · rename_i e; exact ((mt.1 _ _).mpr e).le
    exact large _ _
  | succ t ih =>
    rw [distTable]
    apply le_inf'
    rintro (_|⟨e,_|_⟩) _
    · exact ih _
    · simp only [offer]; split
      · subst x
        have a := sh.2 _ _ _ _ (Walk.edge e).rev
        rw [spend_unit] at a
        exact (mt.2.2 _ _ _).trans (Nat.add_le_add a (ih _))
      exact ih _
    · simp only [offer]; split
      · subst x
        have a := sh.2 _ _ _ _ (Walk.edge e)
        rw [spend_unit] at a
        exact (mt.2.2 _ _ _).trans (Nat.add_le_add a (ih _))
      exact ih _

omit [Fintype X] in
theorem op_upper (c : ℕ) (w : Walk G x y f S) (z : X) (t : ℕ) :
    distTable G c (spend G f + t) x z ≤ spend G f + distTable G c t y z ∧
    distTable G c (spend G f + t) y z ≤ spend G f + distTable G c t x z := by
  induction w generalizing t with
  | stay => simp [spend]
  | edge e =>
    rw [spend_unit]
    have ht := G.pos e
    have step (a : X) (dir : Bool) :
        distTable G c (G.w e+t) a z ≤ offer G (distTable G c t) a z (some (e,dir)) := by
      apply (decreases G c a z (show t+1 ≤ G.w e+t by omega)).trans
      rw [distTable]
      exact inf'_le _ (mem_univ _)
    constructor
    · simpa [offer] using step (G.a e) true
    simpa [offer] using step (G.b e) false
  | rev _ ih => exact (ih t).symm
  | @cat a b h f g A B u v ih jh =>
    rw [spend_add]
    constructor
    · rw [add_assoc,add_assoc]
      exact (ih (spend G g + t)).1.trans (Nat.add_le_add_left (jh t).1 _)
    rw [add_comm (spend G f),add_assoc,add_assoc]
    exact (jh (spend G f + t)).2.trans (Nat.add_le_add_left (ih t).2 _)

omit [Fintype X] in
theorem table_eq (sh : Shortest G d) (c : ℕ) (large : ∀ x y, d x y ≤ c) : matrix G c = d := by
  funext x y
  obtain ⟨f,S,w,e⟩ := sh.1 x y
  apply le_antisymm _ (op_lower sh c large c x y)
  apply (decreases G c x y (large x y)).trans
  simpa [e,distTable] using (op_upper c w y 0).1

theorem compute (root : X) (eu : Euler G f) {c : ℕ} (h : spend G f ≤ c) :
    Shortest G (matrix G c) ∧ Metric (matrix G c) := by
  obtain ⟨d,sh,mt⟩ := metric_exists root eu
  obtain ⟨g,u,b⟩ := traverse root eu
  have bd (x y : X) : d x y ≤ c := by
    obtain ⟨f₁,f₂,_,_,a,_,eq,_⟩ := (u.rotate x (mem_univ _)).cut y (mem_univ _)
    have p := sh.2 _ _ _ _ a
    rw [←eq,spend_add] at b
    omega
  rw [table_eq sh _ bd]
  exact ⟨sh,mt⟩
end Journey
