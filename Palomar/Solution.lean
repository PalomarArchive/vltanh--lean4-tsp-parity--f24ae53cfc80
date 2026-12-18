module
public import TSP

@[expose] public section
namespace Star
variable {k m n r : ℕ}

/-- For every reciprocal packing tolerance the inequality holds for
    all labelings on one connected graph at every sufficiently large size. -/
theorem arbitrarilyLarge (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∃ π : Pairing k,
    Good π ∧ Connected π ∧ Sparse π B ∧ Thin π B := by
  exact rich B

theorem unboundedGap (p q : ℕ) (_hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    ∃ r : ℕ, 3 ≤ r ∧ p*(80*r+8) + 108*q < q*(81*r) ∧
      ∃ K : ℕ, ∀ l ≥ K, ∃ T : Template (2*l),
        Good T.π ∧ Connected T.π ∧ Sparse T.π r ∧ Thin T.π r ∧ Gap T r := by
  exact network_gap p q _hp hq ratio

theorem xorGap (p q : ℕ) (hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    ∃ r : ℕ, 3 ≤ r ∧ p*(80*r+8) + 108*q < q*(81*r) ∧
    ∀ D : ℕ, 0 < D → ∃ t : ℕ, 0 < t ∧ ∃ T : Template (2*(t*D)),
    ∀ {m n : ℕ} (A : XOR m n D),
      (∀ d, violations (balanceXOR A t) d = 4*t*errors A d) ∧
      ((∃ d, r*errors A d ≤ m) → ∃ w : Flow n (4*t*m) (2*(t*D)) r,
        EvenFlow T (balanceXOR A t) w ∧ Spanning T (balanceXOR A t) w ∧
        networkCost T (balanceXOR A t) w ≤ (80*r+8)*(4*t*m)) ∧
      ((∀ d, r*m ≤ 2*r*errors A d + 2*m) → ∀ w : Flow n (4*t*m) (2*(t*D)) r,
        EvenFlow T (balanceXOR A t) w → Spanning T (balanceXOR A t) w →
        81*r*(4*t*m) ≤ networkCost T (balanceXOR A t) w + 108*(4*t*m)) := by
  exact source_gap p q hp hq ratio

theorem compareCost {T : Template k} {p q : ℕ} (_hq : 0 < q)
    (sep : p*(80*r+8) + 108*q < q*(81*r)) (gap : Gap T r)
    (hm : 0 < m) (F : Formula m n k) (w : Flow n m k r)
    (he : EvenFlow T F w) (hs : Spanning T F w)
    (approx : ∀ u : Flow n m k r, EvenFlow T F u → Spanning T F u →
      q * networkCost T F w ≤ p * networkCost T F u) :
    (Yes r F → q * networkCost T F w ≤ p * ((80*r+8)*m)) ∧
    (No r F → p * ((80*r+8)*m) < q * networkCost T F w) := by
  exact distinguish _hq sep gap hm F w he hs approx

theorem metricTSP (p q : ℕ) (hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    Reduction p q := by
  exact reduction p q hp hq ratio

theorem ratio99 : Reduction 99 98 := by
  exact metricTSP 99 98 (by decide) (by decide) (by decide)

theorem pathTSP (p q : ℕ) (hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    PathReduction p q := by
  exact path_reduction p q hp hq ratio
end Star

namespace TSP.Barrier
theorem realDecay {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ z v : ℝ, 0 < z ∧ 1 ≤ v ∧ z*v ≤ 1 ∧ z ≤ x^2 ∧
      R x 4 z v ^ 499 * R x 6 z v ^ 141 ≤ 1 - x^2/100000 := by
  exact TSP.Mix.decay hx hx1

theorem strictBounds {z v : ℝ} (hz : 0 < z) (hv : 0 < v) :
    1 < R (79/80) 4 z v ∧ 1 < R (79/80) 4 z v ^ 85 * R (79/80) 6 z v ^ 24 := by
  exact inequalities hz hv

theorem commonCeiling {z v : ℝ} (hz : 0 < z) (hv : 0 < v)
    {a c : ℕ} (h : 0 < a+c)
    (test : R (79/80) 4 z v ^ a * R (79/80) 6 z v ^ c ≤ 1) :
    24*a < 85*c ∧ limit a c < 16443/16201 := by
  exact ceiling hz hv h test
end TSP.Barrier

namespace Dense
theorem mixedGraph (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∃ π : Pairing k, Good π ∧ Thin π B := by
  exact graph B
end Dense

namespace Dense.Block
open TSP.Mix TSP.Barrier

theorem profileIdentity {h : ℕ} {x z v : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v) (hb : z*v ≤ 1) :
    (∑ s : Bits h, value x z v s) = count h x z v (enumerate h) := by
  exact value_eq hx hz hv hb
end Dense.Block

namespace Dense.Bill
theorem billGap (p q : ℕ) (_hp : q ≤ p) (_hq : 0 < q) (ratio : 95131*p < 96552*q) :
    ∃ r : ℕ, 0 < r ∧ p*(95131*r+2842)+2842*q < q*(96552*r) ∧
    ∀ D : ℕ, 0 < D → ∃ K : ℕ, ∀ s ≥ K, 0 < s ∧
      ∃ π : Pairing (s*D), Good π ∧ Thin π r ∧
      ∃ W : Star.Port (2*(1421*s*D)) ≃ Port (s*D),
      ∀ {m n : ℕ} (A : Star.XOR m n D), Gap p q r (1421*s) π A W := by
  exact reduction p q _hp _hq ratio
end Dense.Bill

attribute [local instance high] Zero.ofOfNat0 instPowNat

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

open TSP.Mix

/-- Lemma `lem:uniform`. The same interval comparisons at real coordinates. -/
theorem realUniformDecay (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) :
    realMargin low (scale (10^20) (binomial 19) ++ List.replicate 18 0) (2*u+2*v) v ∧
    realMargin high (List.replicate 10 0 ++ scale (17^17) (binomial 19) ++
      List.replicate 10 0) (2*u+2*v) (u+2*v) ∧
    realMargin (star true) (scale 256 (binomial 9) ++ List.replicate 10 0) (5*u+5*v) (3*v) ∧
    realMargin (star false) (scale (32^5) (binomial 9)) (5*u+5*v) (3*u+5*v) := by
  have hl : low = treeLowP := by unfold low; rw [lowTreeExpansion]; rfl
  have hh : high = treeHighP := by unfold high; rw [highTreeExpansion]; rfl
  rw [hl, hh, lowStarExpansion, highStarExpansion,
    ← rhsTrees.1, ← rhsTrees.2, ← rhsStars.1, ← rhsStars.2]
  exact realIntervals u v hu hv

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
    limit .star .metric 81 80 ∧ limit .star .graphic 181 180 ∧
    limit .star .subcubic 209 208 ∧ limit .star .two 403 402 ∧
    limit .star .twoSubcubic 411 410 ∧
    limit .tree .metric 69 68 ∧ limit .tree .graphic 153 152 ∧
    limit .tree .subcubic 177 176 ∧
    limit .mixture .metric 1359 1339 ∧ limit .mixture .graphic 3011 2991 ∧
    limit .mixture .subcubic 871 866 ∧
    limit .weighted .metric 8901 8770 ∧ limit .weighted .graphic 19721 19590 ∧
    limit .weighted .subcubic 22819 22688 ∧
    limit .dense .metric 96552 95131 ∧ limit .dense .graphic 30560 30357 ∧
    limit .dense .subcubic 247525 246104 := by
  exact limits
end TSP.Mixed

open Finset
namespace TSP.Parity
variable {p n : ℕ} (e : Fin p → Fin p → ℕ) (f : Fin p → Fin n → ℕ)

theorem frameworkBound (s : Fin n → ℕ) (b : ℕ) (hp : 8 ≤ p)
    (sym : ∀ x y, e x y = e y x)
    (row : ∀ x, (∑ y, e x y) + ∑ i, f x i = 3)
    (capacity : ∀ i, (∑ x, f x i) ≤ 2 * s i + 2)
    (good : Minority e f) (pack : ∀ Q, Packing e f Q → #Q ≤ b) :
    let a := ((p + ∑ i, s i : ℕ) : ℝ) / p
    let δ := (48 + 20 * (b : ℝ)) / p
    3 * p ≤ 2 * (p + ∑ i, s i) + 48 + 20 * b ∧
      3/2 ≤ a + δ/2 ∧ 1 + 1/(18*a+8) ≤ 36/35 + δ/100 := by
  exact barrier e f s b hp sym row capacity good pack
end TSP.Parity

namespace Dense.Tree
theorem mixedTours (p q : ℕ) (_hp : q ≤ p) (_hq : 0 < q) (ratio : 95131*p < 96552*q) :
    Board.Reduction p q 1421 95131 2845 := by
  exact reduction p q ratio
theorem ratio68 : Board.Reduction 68 67 1421 95131 2845 := by
  exact mixedTours 68 67 (by decide) (by decide) (by decide)
end Dense.Tree

namespace TSP.Parity.PortGraph
open Filter Topology
theorem graphBound {V : Type} [Fintype V] (G : PortGraph V) (b : ℕ)
    (hp : 8 ≤ G.count) (good : G.Good) (bound : G.PackingBound b) :
    let a := (Fintype.card V : ℝ) / G.count
    let δ := (48 + 20 * (b : ℝ)) / G.count
    3 * G.count ≤ 2 * Fintype.card V + 48 + 20 * b ∧
      3/2 ≤ a + δ/2 ∧ 1 + 1/(18*a+8) ≤ 36/35 + δ/100 := by
  exact finite_bound G b hp good bound

theorem graphCeiling {V : ℕ → Type} [∀ j, Fintype (V j)] (G : ∀ j, PortGraph (V j))
    (B : ℕ → ℕ) (good : ∀ j, (G j).Good) (bound : ∀ j, (G j).PackingBound (B j))
    (large : Tendsto (fun j => (G j).count) atTop atTop)
    (thin : Tendsto (fun j => (B j : ℝ) / (G j).count) atTop (𝓝 0)) :
    let a := fun j => (Fintype.card (V j) : ℝ) / (G j).count
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, 3/2 - ε ≤ a j) ∧
      limsup (fun j => 1 + 1 / (18 * a j + 8)) atTop ≤ 36/35 := by
  exact graph_limit G B good bound large thin
end TSP.Parity.PortGraph

namespace Weighted
open Journey Board
variable {X : Type} {N : ℕ} [Fintype X] [DecidableEq X] {p q H U : ℕ}
  {yes no : Prop} {d : X → X → ℕ} {x : X}
theorem degreeThree (e : X ≃ Fin N) (hd : Metric d)
    (gap0 : Separates p q H U yes no (Tour x) (fun o => fare d x o x)) (y : X) (ne : x ≠ y) :
    let L := scale p H N
    let D := distance e L d
    let V := L*U + H*extra N
    Realizes (Adj e) D ∧
    Separates p q H V yes no (Tour (x,x)) (fun o => fare D (x,x) o (x,x)) ∧
    Separates p q H V yes no (Path (x,x) (x,y)) (fun o => fare D (x,x) o (x,y)) := by
  exact preserve e hd gap0 y ne
end Weighted

namespace Single
theorem singleTours (p q : ℕ) (_hp : q ≤ p) (_hq : 0 < q) (ratio : 68*p < 69*q) :
    Board.Reduction p q 1 68 4 := by
  exact reduction p q ratio
end Single

namespace Fixture
theorem graphicTours (p q : ℕ) (h : 30357*p < 30560*q) :
    GraphicReduction p q 14 6 424998 4 ringCheck clique := by exact graphic_four p q h
theorem subcubicTours (p q : ℕ) (h : 246104*p < 247525*q) :
    GraphicReduction p q 16 14 492208 3 checker cubic := by exact graphic_three p q h
theorem twoTours (p q : ℕ) (h : 402*p < 403*q) : JumpReduction p q 4 clique := by exact jump_four p q h
theorem twoSubcubicTours (p q : ℕ) (h : 410*p < 411*q) : JumpReduction p q 3 cubic := by exact jump_three p q h
end Fixture
namespace Fixture
open Journey Weighted
variable {X : Type} [DecidableEq X] {cost : X → X → ℕ} {c d b q r K D m : ℕ} {Y N : Prop}
variable [Fintype X]
theorem scaledTours (hc : 0 < c)
    (h : PairTest (q*c+r*(c+d)) (q*c) D b K m Y N cost) :
    let f := stretch cost c d
    Metric f ∧ Sharp f c d ∧ Degree f (c+d) b ∧
    ∀ x y l, Order x y l →
      (∀ u, Order x y u → q * fare f x l y ≤ (q+r) * fare f x u y) →
      (Y → q*c*(K*1*4*fare cost x l y) ≤ (q*c+r*(c+d))*((K*D+2*1)*m)) ∧
      (N → (q*c+r*(c+d))*((K*D+2*1)*m) < q*c*(K*1*4*fare cost x l y)) := by exact scaled_test hc h
end Fixture
