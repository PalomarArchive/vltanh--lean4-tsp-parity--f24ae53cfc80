module
public import Parity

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
