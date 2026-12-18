module
public import TSP.Parity.Readback
public import TSP.Parity.Distances

@[expose] public section
noncomputable section
namespace Star
open Journey Finset
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2048
variable {k n m l D : ℕ}

theorem dimensions (F : Formula m n k) (l : ℕ) :
    Fintype.card (City n m k l) = 1 + 28*(l+1)*m ∧
    2*Fintype.card (Road n m k l) = (51+56*(l+1))*m := by
  have u := size F
  have t := congrArg (fun z => l*z) u
  simp only [City,Site,Joint,Bundle,Road,Segment,Rails,Link,Port,Stub,Fintype.card_option,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,I]
  constructor <;> nlinarith

theorem work_bound (F : Formula m n k) (l : ℕ) :
    offers n m k l ≤ (82*(l+1)+6)*(1+28*(l+1))^2*(52+56*(l+1))*(m+1)^4 := by
  obtain ⟨a,b⟩ := dimensions F l
  rw [offers,rounds,a,b]
  have c : 1 + 28*(l+1)*m ≤ (1+28*(l+1))*(m+1) := by nlinarith
  have e : 1 + (51+56*(l+1))*m ≤ (52+56*(l+1))*(m+1) := by nlinarith
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show m ≤ m+1 by omega))
    (Nat.pow_le_pow_left c 2)) e).trans_eq (by ring)

theorem computed {T : Template k} (th : Thin T.π (l+1)) (F : Formula m n k) :
    Shortest (graph T F l) (output T F l) ∧ Metric (output T F l) := by
  let d : Fin n → Bool := fun _ => false
  have v : violations F d ≤ m := by
    have t : ∀ z : Triple, bad z ≤ 1 := by decide +kernel
    have h := sum_le_card_nsmul (univ : Finset (Fin m))
      (fun i => bad (fun j => lit F d (i,j))) 1 (fun i _ => t _)
    rw [card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
    exact h
  obtain ⟨w,he,hs,c⟩ := upper (l+1) th F d
  obtain ⟨eu,sp⟩ := to_eulerian he hs
  apply compute (hubCity n m k l) eu
  rw [sp,rounds]
  have u := le_of_mul_le_mul_left c (Nat.succ_pos l)
  nlinarith [Nat.mul_le_mul_left (l+1) v]

theorem metric_of_gap (t : ℕ) {T : Template (2*(t*D))} (th : Thin T.π (l+1))
    (gap : Gap T (l+1)) : MetricGap (D:=D) l t T := by
  intro m n A
  let F := balanceXOR A t
  obtain ⟨sh,met⟩ := computed th F
  obtain ⟨a,b⟩ := dimensions F l
  refine ⟨met,a,b,work_bound F l,?_,?_⟩
  · rintro ⟨x,hx⟩
    have y : Yes (l+1) F := by
      refine ⟨x,?_⟩
      rw [show F = balanceXOR A t from rfl,score_balance,mul_left_comm (l+1) (4*t)]
      exact Nat.mul_le_mul_left _ hx
    obtain ⟨w,hw,s,c⟩ := (gap F).1 y
    obtain ⟨e,eq⟩ := to_eulerian hw s
    obtain ⟨o,v,p⟩ := to_tour sh (hubCity _ _ _ _) e
    exact ⟨o,v,(p.trans_eq eq).trans c⟩
  intro h o vo
  have no : No (l+1) F := by
    intro x
    rw [show F = balanceXOR A t from rfl,score_balance,mul_left_comm (l+1) (4*t),
      mul_left_comm (2*(l+1)) (4*t),mul_left_comm 2 (4*t),← mul_add]
    exact Nat.mul_le_mul_left _ (h x)
  obtain ⟨f,hf,w⟩ := to_euler sh vo
  obtain ⟨u,hu,su,cost⟩ := from_euler f hf
  have p := (gap F).2 no u hu su
  rw [cost,w] at p
  exact p

theorem metric_reduction (p q : ℕ) (hp : q ≤ p) (hq : 0 < q) (ratio : 80*p < 81*q) :
    ∃ l : ℕ, 3 ≤ l+1 ∧ p*(80*(l+1)+8) + 108*q < q*(81*(l+1)) ∧
      ∀ D : ℕ, 0 < D → ∃ K : ℕ, ∀ t ≥ K, 0 < t ∧
        ∃ T : Template (2*(t*D)), MetricGap (D:=D) l t T := by
  obtain ⟨_|l,hr,sep,K,h⟩ := network_gap p q hp hq ratio
  · omega
  refine ⟨l,hr,sep,fun D hd => ⟨K+1,fun t ht => ⟨by omega,?_⟩⟩⟩
  obtain ⟨T,_,_,_,th,gap⟩ := h (t*D) (le_trans (by omega) (Nat.le_mul_of_pos_right t hd))
  exact ⟨T,metric_of_gap t th gap⟩

theorem tour_comparison {p q r M : ℕ} {X : Type} {d : X → X → ℕ} {root : X}
    (sep : p*(80*r+8)+108*q < q*(81*r)) (hm : 0 < M)
    (o : List X) (visit : Tour root o)
    (approx : ∀ u, Tour root u → q * fare d root o root ≤ p * fare d root u root) :
    ((∃ u, Tour root u ∧ fare d root u root ≤ (80*r+8)*M) →
      q * fare d root o root ≤ p * ((80*r+8)*M)) ∧
    ((∀ u, Tour root u → 81*r*M ≤ fare d root u root + 108*M) →
      p * ((80*r+8)*M) < q * fare d root o root) := by
  constructor
  · rintro ⟨u,v,c⟩
    exact (approx u v).trans (Nat.mul_le_mul_left _ c)
  intro no
  have a := Nat.mul_le_mul_left q (no o visit)
  have b := Nat.mul_lt_mul_of_pos_right sep hm
  nlinarith
end Star
