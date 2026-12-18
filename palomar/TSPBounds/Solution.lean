module

public import TSP.Mixed
public import TSP.Weighted
public import TSP.Quantitative

@[expose] public section

namespace TSP.Rates
open TSP.Hom TSP.Block

/-- Strip the known outer zero coefficients, retaining homogeneous degrees. -/
def low := (lowTree.drop 6).take 29
def high := (highTree.drop 1).take 30

/-- At Y/X the rate P²/R has deficit strictly greater than (Y/X)²/32.
    The second clause clears denominators for all numbers of block pairs. -/
def decay (p r : Poly) (x y : Nat) : Prop :=
  32 * (ev x y p ^ 2 * x^2) + y^2 * ev x y r < 32 * (ev x y r * x^2) ∧
  ∀ n : Nat, (32 * (ev x y p ^ 2 * x^2))^n ≤ ((32*x^2-y^2)*ev x y r)^n

open TSP.Cert

private theorem amplify {p r : Poly} {x y : Nat} (h : margin p r x y) :
    decay p r x y := by
  refine ⟨h, fun n => Nat.pow_le_pow_left ?_ n⟩
  unfold margin at h
  rw [Nat.sub_mul, Nat.mul_right_comm 32 (x^2), Nat.mul_assoc 32]
  omega

/-- **Individual blocks** (`lem:uniform`). Uniform in the rational point and the number of repetitions.
    The first two clauses cover the parity tree, the last two the star.
    The intervals are (0,1/2], (1/2,1], (0,3/5] and (3/5,1]. -/
theorem uniformDecay (u v : Nat) (hv : 0 < v) :
    decay low (scale (10^20) (binomial 19) ++ List.replicate 18 0) (2*u+2*v) v ∧
    decay high (List.replicate 10 0 ++ scale (17^17) (binomial 19) ++
      List.replicate 10 0) (2*u+2*v) (u+2*v) ∧
    decay (star true) (scale 256 (binomial 9) ++ List.replicate 10 0) (5*u+5*v) (3*v) ∧
    decay (star false) (scale (32^5) (binomial 9)) (5*u+5*v) (3*u+5*v) := by
  have hl : low = treeLowP := by unfold low; rw [lowTreeExpansion]; rfl
  have hh : high = treeHighP := by unfold high; rw [highTreeExpansion]; rfl
  rw [hl, hh, lowStarExpansion, highStarExpansion,
    ← rhsTrees.1, ← rhsTrees.2, ← rhsStars.1, ← rhsStars.2]
  refine ⟨amplify ?_, amplify ?_, amplify ?_, amplify ?_⟩
  · simpa only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using treeLowMargin u v hv
  · simpa only [Nat.one_mul] using treeHighMargin u v hv
  · simpa only [Nat.zero_mul, Nat.zero_add] using starLowMargin u v hv
  · exact starHighMargin u v hv

end TSP.Rates

namespace TSP.Mix
open TSP.Hom TSP.Block

def actualTop (h : Nat) (r : Row) : Poly :=
  (enumerate h).foldr
    (fun f p => plus (upper h r f) p) (List.replicate (10*h+1) 0)

def actualRate (r : Row) (x y : Nat) : Prop :=
  ∀ n : Nat, 0 < n →
    (ev x y (actualTop 4 r) ^ 7 * ev x y (actualTop 6 r) ^ 2)^n <
    (ev x y (base 4 r) ^ 7 * ev x y (base 6 r) ^ 2)^n

def sharpRate (r : Row) (x y : Nat) : Prop :=
  ∀ n : Nat, 0 < n →
    (ev x y (actualTop 4 r) ^ 46 * ev x y (actualTop 6 r) ^ 13)^n <
    (ev x y (base 4 r) ^ 46 * ev x y (base 6 r) ^ 13)^n

end TSP.Mix

namespace TSP.Rates
open TSP.Mix

/-- **Mixtures** (`lem:mixtures`). Each transformed envelope gives strict decay for every
    positive power of the seven-to-two product, including the last endpoint. -/
theorem mixture (x y : Nat) (hy : 0 < y) :
    actualRate first x y ∧ actualRate middle x y ∧ actualRate last x y := by
  have h4 (r : Mix.Row) : actualTop 4 r = top 4 r := by
    unfold actualTop
    rw [allFour]
    rfl
  have h6 (r : Mix.Row) : actualTop 6 r = top 6 r := by
    unfold actualTop
    rw [allSix]
    rfl
  simp only [actualRate, h4, h6]
  exact compressedDecay x y hy


/-- **Mixtures** (`lem:mixtures`). The weighted mixture uses 46 four-port and 13 six-port blocks.
    The upper range is split at the rational point 19/20. -/
theorem weightedMixture (x y : Nat) (hy : 0 < y) :
    sharpRate first x y ∧ sharpRate middle x y ∧
    sharpRate penultimate x y ∧ sharpRate endpoint x y := by
  have h4 (r : Mix.Row) : actualTop 4 r = top 4 r := by
    unfold actualTop
    rw [allFour]
    rfl
  have h6 (r : Mix.Row) : actualTop 6 r = top 6 r := by
    unfold actualTop
    rw [allSix]
    rfl
  simp only [sharpRate, h4, h6]
  obtain ⟨a,b,c,d⟩ := sharper x y hy
  exact ⟨fun _ hn => Nat.pow_lt_pow_left a (Nat.ne_of_gt hn),
    fun _ hn => Nat.pow_lt_pow_left b (Nat.ne_of_gt hn),
    fun _ hn => Nat.pow_lt_pow_left c (Nat.ne_of_gt hn),
    fun _ hn => Nat.pow_lt_pow_left d (Nat.ne_of_gt hn)⟩

end TSP.Rates

namespace TSP.Mixed
theorem decision (d : Density) (f : Family) (path : Bool) (p q : Nat)
    (ratio : p * f.base d < q * (f.base d + d.H)) {X : Type} (s : Source X)
    (g : Realization s f path (precision p q d) d) (o : Tour g.target)
    (approx : ∀ u : Tour g.target, q * o.cost ≤ p * u.cost) :
    (s.Yes (precision p q d) → g.accept p q o = true) ∧
    (s.No (precision p q d) → g.accept p q o = false) := by
  exact transfer d f path p q ratio s g o approx

theorem ratios :
    limit .tree .metric 69 68 ∧ limit .tree .graphic 153 152 ∧
    limit .tree .subcubic 177 176 ∧ limit .tree .two 403 402 ∧
    limit .tree .twoSubcubic 411 410 ∧
    limit .mixture .metric 1359 1339 ∧ limit .mixture .graphic 3011 2991 ∧
    limit .mixture .subcubic 871 866 ∧
    limit .weighted .metric 8901 8770 ∧ limit .weighted .graphic 19721 19590 ∧
    limit .weighted .subcubic 22819 22688 ∧
    limit .dense .metric 96552 95131 ∧ limit .dense .graphic 30560 30357 ∧
    limit .dense .subcubic 247525 246104 := by
  exact limits
end TSP.Mixed
