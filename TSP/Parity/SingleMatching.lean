module
public import TSP.Parity.SingleBank
public import TSP.Parity.Payment

@[expose] public section
noncomputable section
namespace Single
open Finset Dense.Draw
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
variable {k : ℕ}

def bad (s t : Bank 19 k) :=
  ∃ p q, Valid s p ∧ Valid t q ∧ penalty s p + penalty t q < ports p + ports q ∧
    penalty s p + penalty t q < 3*k

theorem rate : Rate (k:=k) bad := by
  apply rate_of_bound
  intro j x hx hx1
  obtain ⟨z,v,hz,hv,hb,hs,h⟩ := partition hx hx1
  have vp : 0 < v := by linarith
  have t : ((classSet (k:=k) bad j).card:ℝ) * (x^2)^j * (z*v)^(3*k) ≤
      z * (W x z v ^ k)^2 := by
    rw [← total_eq]
    apply weighted_count _ (total_nn hx hz hv) hz
    rintro s t ⟨p,q,u,w,a,b⟩ is it
    exact pair_cost hx hz hv hb a b (is ▸ total_le hx hz hv u) (it ▸ total_le hx hz hv w)
  apply le_of_mul_le_mul_right _ (show 0 < (z*v)^(3*k) by positivity)
  apply t.trans
  rw [← pow_mul, mul_comm k 2, pow_mul]
  apply le_trans (mul_le_mul hs (pow_le_pow_left₀ (sq_nonneg _) h k)
    (pow_nonneg (sq_nonneg _) _) (sq_nonneg x))
  rw [mul_pow, ← pow_mul, mul_left_comm, mul_comm ((z*v)^(3*k)),mul_assoc]

def Good (π : Pairing 19 k) :=
  ∀ s t, agrees π s t → ∀ p q, Valid s p → Valid t q →
    min (ports p + ports q) (6*k - (ports p + ports q)) ≤ penalty s p + penalty t q

def Opp (a b : Data) := a.bit = !b.bit ∧ a.mix = b.mix

theorem Opp.fork' {a b c d e f : Data} (h : Opp a d) (g : Opp b e) (r : Opp c f) :
    Opp (fork a b c) (fork d e f) := by
  cases x : d.bit <;> cases y : e.bit <;> cases z : f.bit <;>
    simp [Opp,fork,split,h.1,g.1,r.1,h.2,g.2,r.2,x,y,z]

def flip (s : Bank 19 k) : Bank 19 k := fun i => !(s i)
def inverse (p : Choices k) : Choices k := fun i j => !(p i j)

theorem flip_ok {s : Bank 19 k} {p : Choices k} (h : Valid s p) :
    Valid (flip s) (inverse p) ∧ penalty (flip s) (inverse p) = penalty s p := by
  have e (i : Fin k) :
      Opp (side (state (flip s) (inverse p) i).1) (side (state s p i).1) ∧
      Opp (middle (state (flip s) (inverse p) i).2) (middle (state s p i).2) := by
    simp only [side,middle,outer,leaf,graft,state,pack]
    constructor <;> repeat' first | apply Opp.fork' | exact ⟨rfl,rfl⟩
  constructor
  · intro i
    unfold ok
    rw [(e i).1.1,(e i).2.1,show (side (state s p i).1).bit = _ from h i]
  exact sum_congr rfl fun i _ => congrArg₂ (· + ·) (e i).1.2 (e i).2.2

theorem flipped (p : Choices k) : ports p + ports (inverse p) = 3*k := by
  rw [ports,ports,← sum_add_distrib]
  have one (b : Bool) : b.toNat + (!b).toNat = 1 := by cases b <;> rfl
  simp [← sum_add_distrib,inverse,one,mul_comm]

theorem good {π : Pairing 19 k} (h : Avoids π bad) : Good π := by
  intro s t w p q hp hq
  by_contra! v
  by_cases l : 2 * weight s ≤ 19*k
  · exact h s t w l ⟨p,q,hp,hq,by omega,by omega⟩
  have e : support (flip s) = (support s)ᶜ := by ext; simp [support,flip]
  have a : weight (flip s) + weight s = 19*k := by
    rw [weight,weight,e,card_compl,Nat.sub_add_cancel (card_le_univ _),stub_card]
  obtain ⟨u,b⟩ := flip_ok hp
  obtain ⟨r,c⟩ := flip_ok hq
  have := flipped p
  have := flipped q
  exact h (flip s) (flip t) (fun i => congrArg Bool.not (w i)) (by omega)
    ⟨inverse p,inverse q,u,r,by omega,by omega⟩

/-- A matching of the three-port blocks in Proposition `prop:matching`. -/
theorem graph (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∃ π : Pairing 19 k, Good π ∧ Thin π B := by
  obtain ⟨K,h⟩ := existence 19 (by decide) (by decide) B
  refine ⟨K,fun k hk => ?_⟩
  obtain ⟨π,p,q⟩ := h k hk bad rate
  exact ⟨π,good p,q⟩
end Single
