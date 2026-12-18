module
public import TSP.Parity.Reduction

@[expose] public section
noncomputable section
namespace Star
open Journey
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000
variable {D : ℕ}

/-- **Metric reduction** (`thm:metric`). The ratio separates the two promised cost bounds. -/
theorem reduction (p q : ℕ) (hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    Reduction p q := by
  obtain ⟨l,hl,sep,H⟩ := metric_reduction p q hp hq ratio
  refine ⟨l,hl,sep,fun D hd => ?_⟩
  obtain ⟨K,u⟩ := H D hd
  refine ⟨K,fun t ht => ?_⟩
  obtain ⟨pos,T,g⟩ := u t ht
  refine ⟨pos,T,g,?_⟩
  intro m n hm A
  dsimp only
  intro o v approx
  obtain ⟨_,_,_,_,y,no⟩ := g A
  have r := tour_comparison sep (show 0 < 4*t*m by positivity) o v approx
  exact ⟨fun x => r.1 (y x),fun x => r.2 (no x)⟩
end Star
