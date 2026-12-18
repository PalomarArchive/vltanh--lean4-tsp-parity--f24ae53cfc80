module
public import TSP.Parity.GraphCycles

@[expose] public section
noncomputable section
namespace TSP.Parity.PortGraph
open Filter Topology

/-- The finite form of `thm:density` for loopless multigraphs. -/
theorem finite_bound {V : Type} [Fintype V] (G : PortGraph V) (b : ℕ)
    (hp : 8 ≤ G.count) (good : G.Good) (bound : G.PackingBound b) :
    let a := (Fintype.card V : ℝ) / G.count
    let δ := (48 + 20 * (b : ℝ)) / G.count
    3 * G.count ≤ 2 * Fintype.card V + 48 + 20 * b ∧
      3/2 ≤ a + δ/2 ∧ 1 + 1/(18*a+8) ≤ 36/35 + δ/100 := by
  classical
  obtain ⟨n,⟨L⟩⟩ := layout hp good
  have h := barrier L.e L.f L.size b hp L.sym L.row L.cap (L.minority good) (L.pack bound)
  rw [L.number] at h
  exact h

/-- Theorem `thm:density` for any growing family with sublinear cycle packing. -/
theorem graph_limit {V : ℕ → Type} [∀ j, Fintype (V j)] (G : ∀ j, PortGraph (V j))
    (B : ℕ → ℕ) (good : ∀ j, (G j).Good) (bound : ∀ j, (G j).PackingBound (B j))
    (large : Tendsto (fun j => (G j).count) atTop atTop)
    (thin : Tendsto (fun j => (B j : ℝ) / (G j).count) atTop (𝓝 0)) :
    let a := fun j => (Fintype.card (V j) : ℝ) / (G j).count
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, 3/2 - ε ≤ a j) ∧
      limsup (fun j => 1 + 1 / (18 * a j + 8)) atTop ≤ 36/35 :=
  limit_of_finite (fun j => (G j).count) (fun j => Fintype.card (V j)) B
    (fun j hj => ((G j).finite_bound _ hj (good j) (bound j)).2) large thin
end TSP.Parity.PortGraph
