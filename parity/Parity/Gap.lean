module
public import Parity.Lift

@[expose] public section
noncomputable section
namespace Star
set_option maxHeartbeats 2000000
variable {k m n r : ℕ}

def Yes (r : ℕ) (F : Formula m n k) :=
  ∃ d, r * violations F d ≤ m
def No (r : ℕ) (F : Formula m n k) :=
  ∀ d, r*m ≤ 2*r*violations F d + 2*m

def Gap (T : Template k) (r : ℕ) :=
  ∀ {m n : ℕ} (F : Formula m n k),
    (Yes r F → ∃ w : Flow n m k r, EvenFlow T F w ∧ Spanning T F w ∧
      networkCost T F w ≤ (80*r+8)*m) ∧
    (No r F → ∀ w : Flow n m k r, EvenFlow T F w → Spanning T F w →
      81*r*m ≤ networkCost T F w + 108*m)

theorem gap_of_graph {T : Template k} (hr : 3 ≤ r)
    (g : Good T.π) (h : Thin T.π r) : Gap T r := by
  intro m n F
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨w,he,hs,c⟩ := upper r h F d
    refine ⟨w,he,hs,?_⟩
    have u := le_of_mul_le_mul_left c (show 0 < r by omega)
    nlinarith
  · intro hn w he hs
    obtain ⟨d,hd⟩ := lower g F w he hs
    nlinarith [hn d]

theorem network_gap (p q : ℕ) (_hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    ∃ r : ℕ, 3 ≤ r ∧ p*(80*r+8) + 108*q < q*(81*r) ∧
      ∃ K : ℕ, ∀ l ≥ K, ∃ T : Template (2*l),
        Good T.π ∧ Connected T.π ∧ Sparse T.π r ∧ Thin T.π r ∧ Gap T r := by
  let r := 8*p + 108*q + 3
  have hr : 3 ≤ r := by unfold r;omega
  have sep : p*(80*r+8) + 108*q < q*(81*r) := by
    have h := Nat.mul_le_mul_right r (show 80*p+1 ≤ 81*q by omega)
    have u : 8*p + 108*q < r := by unfold r;omega
    nlinarith
  obtain ⟨K,h⟩ := signed_rich r
  refine ⟨r,hr,sep,K, fun l hl => ?_⟩
  obtain ⟨T,g,c,s,t⟩ := h l hl
  exact ⟨T,g,c,s,t,gap_of_graph hr g t⟩

theorem distinguish {T : Template k} {p q : ℕ} (_hq : 0 < q)
    (sep : p*(80*r+8) + 108*q < q*(81*r)) (gap : Gap T r)
    (hm : 0 < m) (F : Formula m n k) (w : Flow n m k r)
    (he : EvenFlow T F w) (hs : Spanning T F w)
    (approx : ∀ u : Flow n m k r, EvenFlow T F u → Spanning T F u →
      q * networkCost T F w ≤ p * networkCost T F u) :
    (Yes r F → q * networkCost T F w ≤ p * ((80*r+8)*m)) ∧
    (No r F → p * ((80*r+8)*m) < q * networkCost T F w) := by
  constructor
  · intro y
    obtain ⟨u,hu,hc,c⟩ := (gap F).1 y
    exact (approx u hu hc).trans (Nat.mul_le_mul_left p c)
  · intro no
    have a := Nat.mul_le_mul_left q ((gap F).2 no w he hs)
    have b := Nat.mul_lt_mul_of_pos_right sep hm
    nlinarith
end Star
