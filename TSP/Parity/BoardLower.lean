module
public import TSP.Parity.BoardDecode

@[expose] public section
noncomputable section
namespace Board
open Journey Finset
open Star (Chain lengthPaid need repair count3 eqPrice)
set_option maxHeartbeats 2200000
variable {V E P : Type} {n m k l : ℕ} {G : Shape V E P}
variable [Fintype V] [Fintype E] [Fintype P]
variable {T : Signed G k} {F : Star.Formula m n k} {r : Rails n E P → ℕ}
  {c : Bundle n m V → Chain (l+1)}

def baseline (N n m : ℕ) := 6 * (N*n) + 8*m
def error (N n m : ℕ) := 8 * (N*n) + 10*m

theorem checker {L i j d : ℕ} (u v : Chain L)
    (hu : (u.bit+v.bit+i)%2 = 0) (hv : (u.bit+v.bit+j)%2 = 0) (hd : d+j = i+2) :
    L * (6 + 2*(if d = 2 then 1 else 0)) ≤
      2 * (lengthPaid u + lengthPaid v) + L*(i+j) + 8 +
      4*L*(if i+j = 0 then 1 else 0) := by
  have := u.small
  have := v.small
  have a : 6 + 2*(if d = 2 then 1 else 0) ≤ 2*(need u.bit+need v.bit) + (i+j) +
      4*(if i+j = 0 then 1 else 0) := by
    unfold need; split_ifs <;> omega
  apply (Nat.mul_le_mul_left L a).trans
  rw [mul_add,mul_add,mul_left_comm L 2,mul_add L (need _),← mul_assoc L 4,mul_comm L 4]
  have := repair u
  have := repair v
  omega

theorem row {L : ℕ} (t : Star.Triple) (u : Star.I → Chain L) (v : Chain L)
    (hu : ∀ j, (u j).bit = (t j).toNat) (hv : v.bit = (∑ j, (u j).bit) % 2) :
    L * (8 + 2 * Star.bad t) ≤
      (∑ j, (lengthPaid (u j) + L*(t j).toNat)) + 2*lengthPaid v + 10 := by
  have arm (j : Star.I) : L * (if t j then 1 else 2) ≤ lengthPaid (u j) + 2 := by
    have e : (if t j then 1 else 2) = need (u j).bit := by
      rw [hu]; cases t j <;> rfl
    rw [e]; exact repair _
  have st : (if count3 t % 2 = 1 then 1 else 2) = need v.bit := by
    rw [hv]
    simp only [hu,Fin.sum_univ_three]
    change _ = need (count3 t % 2)
    unfold need; split_ifs <;> omega
  have arms := sum_le_sum (s := univ) fun j _ => arm j
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at arms
  have stem := repair v
  rw [← st] at stem
  rw [← Star.eqPrice_eq,eqPrice, mul_add, mul_add, mul_left_comm L 2,sum_add_distrib,← mul_sum]
  have : Fintype.card Star.I = 3 := Fintype.card_fin _
  rw [show (∑ j, (t j).toNat) = count3 t by rw [Fin.sum_univ_three]; rfl]
  omega

theorem charge (h : Tally G) (a : legal T F r c)
    (u : ∀ x, Served G (bit r x) (extra r x)) (x : Fin n) :
    (l+1)*(6*Fintype.card V + 2 * mixed G (read T r x)) ≤
    (∑ v, (2 * (lengthPaid (c (.inl (x,v,true))) + lengthPaid (c (.inl (x,v,false)))) +
    (l+1)*(cnt T r x v true + cnt T r x v false))) + 4*(l+1)*(∑ e, r (x,e) / 2) +
      8*Fintype.card V := by
  have p := sum_le_sum (s := univ) fun v _ => checker
    (c (.inl (x,v,true))) (c (.inl (x,v,false))) (a.1 x v true) (a.1 x v false) (load_read h T r x v)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,
    sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,
    mul_comm _ 6,mul_comm _ 8] at p
  apply p.trans
  rw [add_right_comm]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (isolated h T r x (u x)))) le_rfl

theorem project (h : Tally G) (g : Good G) (a : legal T F r c) (u : Joined (frame T F l) r c) :
    (l+1)*(baseline (Fintype.card V) n m + 2*Star.violations F (fun x => maj (read T r x))) ≤
    cost T F r c + error (Fintype.card V) n m := by
  have p := sum_le_sum (s:=univ) fun x _ => charge h a (served_of_joined u) x
  have e := sum_le_sum (s:=univ) fun i _ => row (fun j => hit T F r (i,j))
    (fun j => c (.inr (.inl (i,j)))) (c (.inr (.inr i))) (fun j => a.2.1 (i,j)) (a.2.2 i)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at p e
  have d := decode h g a
  apply le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 d) _))
  unfold cost error baseline Star.score
  rw [show 6 * (Fintype.card V * n) + 8*m +
      2*((∑ i, Star.bad (fun j => hit T F r (i,j))) + ∑ x, mixed G (read T r x)) =
      (n*(6*Fintype.card V)+2*∑ x, mixed G (read T r x)) +
        (m*8+2*∑ i, Star.bad (fun j => hit T F r (i,j))) by ring, mul_add]
  apply (Nat.add_le_add p e).trans
  rw [show 8*(Fintype.card V*n) = n*(8*Fintype.card V) by ring, mul_comm 10 m]
  omega

/-- Recover an assignment from a connected even multiset of roads. (`lem:network`) -/
theorem lower (h : Tally G) (g : Good G)
    (f : Road n m l V E P → ℕ) (e : Euler (graph T F l) f) :
    ∃ d, (l+1) * (baseline (Fintype.card V) n m + 2*Star.violations F d) ≤
      spend (graph T F l) f + error (Fintype.card V) n m := by
  let r (i : Rails n E P) := f (.inl i)
  let s (b : Bundle n m V) (i : Fin (l+1)) := f (.inr (b,i))
  have eq : counts r s = f := by funext i; cases i <;> rfl
  have eu : Euler (subdivide (frame T F l) l) (counts r s) := eq.symm ▸ e
  let c := canon eu
  have z := (mesh_iff (p:=c)).mp eu
  have p := project h g ((even_iff h).mp z.1) z.2
  rw [← eq,show spend (graph T F l) (counts r s) = cost T F r c from cost_eq (c:=c) (r:=r) (T:=T) (F:=F) h]
  exact ⟨_,p⟩

end Board
