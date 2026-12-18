module
public import Parity.Graph
public import Parity.Routes

@[expose] public section
noncomputable section
open Finset
namespace Star
variable {k B : ℕ}
set_option maxHeartbeats 2000000

abbrev Trail (k : ℕ) := Σ n : ℕ, Route k n
def edges (p : Trail k) : Finset (Stub k) := univ.image (left p.2)

/-- Bound edge-disjoint closed trails after contracting each star. The left
    socket identifies its matching edge. A trail uses at least two edges. -/
def Sparse (π : Pairing k) (B : ℕ) :=
  ∀ P : Finset (Trail k), (∀ p ∈ P, 0 < p.1 ∧ Live π p.2) →
    (P : Set (Trail k)).PairwiseDisjoint edges → B * P.card ≤ k

def brief (π : Pairing k) (L : ℕ) := ∑ n ∈ range (L+1), (active π n).card

theorem sparse_of_brief {π : Pairing k} (h : 2*B * brief π (18*B) ≤ k) : Sparse π B := by
  classical
  intro P valid dis
  let s := P.filter (fun p => p.1 ≤ 18*B)
  let t := P.filter (fun p => ¬ p.1 ≤ 18*B)
  have split : s.card + t.card = P.card := card_filter_add_card_filter_not _
  have incl : s ⊆ (range (18*B+1)).sigma (active π) := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_sigma.mpr ⟨mem_range.mpr (by omega),mem_filter.mpr ⟨mem_univ _,(valid p a).2⟩⟩
  have small := card_le_card incl
  rw [card_sigma] at small
  have hs := le_trans (Nat.mul_le_mul_left _ small) h
  have dt : (t : Set (Trail k)).PairwiseDisjoint edges :=
    fun _ ha _ hb ne => dis (mem_filter.mp ha).1 (mem_filter.mp hb).1 ne
  have ht : t.card * (18*B) ≤ 9*k := calc
    _ = ∑ _p ∈ t, 18*B := by simp
    _ ≤ ∑ p ∈ t, (edges p).card := by
      apply sum_le_sum
      intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      rw [edges, card_image_of_injective _ (valid p a).2.1, card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool]
      omega
    _ = (t.biUnion edges).card := (card_biUnion dt).symm
    _ ≤ 9*k := (card_le_univ _).trans_eq (stub_card _)
  rw [← split, Nat.mul_add]
  rw [Nat.mul_comm t.card, mul_assoc] at ht
  rw [mul_assoc] at hs
  omega

def C (L : ℕ) := ∑ n ∈ range (L+1), 6561^n

theorem count_brief (hk : 0 < k) {L : ℕ} (hl : L ≤ k) :
    (∑ π : Pairing k, brief π L) ≤ C L * Fintype.card (Pairing k) := by
  unfold brief C
  rw [sum_comm, sum_mul]
  exact sum_le_sum fun n hn => expected hk (by have := mem_range.mp hn; omega)

theorem choose_pairing (hk : 0 < k) (hl : 18*B ≤ k)
    (big : 8*budget + 2*(B:ℝ)*C (18*B) < k) :
    ∃ π : Pairing k, Good π ∧ Connected π ∧ Sparse π B := by
  let w : ℝ := 2*(B:ℝ)/k
  have wn : 0 ≤ w := by unfold w; positivity
  have cnt : (∑ π : Pairing k, (brief π (18*B):ℝ)) ≤ (C (18*B):ℝ) * mass k := by
    unfold mass
    exact_mod_cast count_brief hk hl
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have h : (∑ π : Pairing k, (failures π + w * brief π (18*B))) <
      ∑ _π : Pairing k, (1:ℝ) := by
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
    apply lt_of_le_of_lt (add_le_add (all_classes hk) (mul_le_mul_of_nonneg_left cnt wn))
    change _ < mass k
    unfold w
    have mp := mass_pos k
    field_simp
    nlinarith [mul_lt_mul_of_pos_left big mp]
  obtain ⟨π,_,hπ⟩ := exists_lt_of_sum_lt h
  have good : Good π := good_of_small (by
    have : 0 ≤ w * (brief π (18*B):ℝ) := by positivity
    linarith)
  refine ⟨π,good,connected good,sparse_of_brief ?_⟩
  have bound : w * (brief π (18*B):ℝ) ≤ 1 := by linarith [failures_nn π]
  unfold w at bound
  rw [div_mul_eq_mul_div, div_le_iff₀ kp, one_mul] at bound
  exact_mod_cast bound

theorem existence (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∃ π : Pairing k,
    Good π ∧ Connected π ∧ Sparse π B := by
  obtain ⟨K,hK⟩ := exists_nat_gt (8*budget + 2*(B:ℝ)*C (18*B))
  refine ⟨K+18*B+1,fun k hk => choose_pairing (by omega) (by omega) ?_⟩
  exact hK.trans_le (by exact_mod_cast (show K ≤ k by omega))
end Star
