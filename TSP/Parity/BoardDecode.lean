module
public import TSP.Parity.BoardEuler

@[expose] public section
noncomputable section
namespace Board
open Journey Finset
set_option maxHeartbeats 1800000
variable {V E P : Type} {n m k l : ℕ} {G : Shape V E P}
variable [Fintype V] [Fintype E] [Fintype P]
variable {T : Signed G k} {F : Star.Formula m n k} {r : Rails n E P → ℕ}
  {c : Bundle n m V → Star.Chain (l+1)}

theorem load_add (h : Tally G) (f g : E ⊕ P → ℕ) (v : V) :
    G.load (fun i => f i + g i) v = G.load f v + G.load g v := by
  classical
  let z (u : V) := if u = v then 1 else 0
  have a : (∑ u, G.load (fun i => f i + g i) u * z u) =
      (∑ u, G.load f u * z u) + (∑ u, G.load g u * z u) := by
    rw [h,h,h]; simp only [add_mul,sum_add_distrib]; omega
  simpa [z,mul_ite] using a

def read (T : Signed G k) (r : Rails n E P → ℕ) (x : Fin n) (e : E ⊕ P) :=
  Star.recover (T.sign e) (r (x,e))

theorem load_read (h : Tally G) (T : Signed G k) (r : Rails n E P → ℕ) (x : Fin n) (v : V) :
    G.load (fun e => (read T r x e).toNat) v + cnt T r x v false = cnt T r x v true + 2 := by
  conv_rhs => rw [← T.balanced false v]
  simp only [cnt,← load_add h]
  apply congrArg (fun f => G.load f v)
  funext e
  simp only [read,Star.recover]
  cases T.sign e <;> by_cases ht : r (x,e)%2 = 1 <;> simp [ht] <;> omega

theorem even_read (h : Tally G) (a : legal T F r c) (x : Fin n) :
    Even G (read T r x) := by
  intro v
  have := load_read h T r x v
  have := a.1 x v true
  have := a.1 x v false
  omega

def maj (a : E ⊕ P → Bool) := decide (Fintype.card P < 2 * ∑ p, (a (.inr p)).toNat)

def minority (a : E ⊕ P → Bool) :=
  let d := ∑ p, (a (.inr p)).toNat
  min d (Fintype.card P - d)

omit [Fintype E] in
theorem maj_cost (a : E ⊕ P → Bool) :
    (∑ p, Star.changeBit (maj a) (a (.inr p))) ≤ minority a := by
  unfold minority
  dsimp only
  have z (b : Bool) : Star.changeBit false b = b.toNat := by cases b <;> rfl
  have o (b : Bool) : Star.changeBit true b + b.toNat = 1 := by cases b <;> rfl
  unfold maj
  by_cases hm : Fintype.card P < 2 * ∑ p, (a (.inr p)).toNat
  · rw [decide_eq_true hm]
    have e := sum_congr (s₁ := univ) rfl (fun p _ => o (a (.inr p)))
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at e
    omega
  simp only [decide_eq_false hm,z]
  omega

omit [Fintype V] [Fintype E] in
theorem round_cost (T : Signed G k) (F : Star.Formula m n k) (r : Rails n E P → ℕ)
    (loss : Fin n → ℕ) (pay : ∀ x, minority (read T r x) ≤ loss x) :
    Star.violations F (fun x => maj (read T r x)) ≤ Star.score (hit T F r) + ∑ x, loss x := by
  apply (Star.score_change _ _).trans
  apply Nat.add_le_add_left
  let f (u : Fin n × Star.Port k) :=
    Star.changeBit (maj (read T r u.1)) (read T r u.1 (.inr (T.slots u.2)))
  have eq (p : Fin m × Star.I) :
      Star.changeBit (Star.lit F (fun x => maj (read T r x)) p) (hit T F r p) = f (F p) := by
    have t (u v : Bool) (i : ℕ) :
        Star.changeBit (decide (u = v)) (decide (i%2=1)) = Star.changeBit u (Star.recover v i) := by
      cases u <;> cases v <;> by_cases hi : i%2 = 1 <;> simp [Star.recover,Star.changeBit,hi]
    simp only [Star.lit,hit,bit,f,read,T.polarity,t]
  simp_rw [eq]
  rw [Equiv.sum_comp,Fintype.sum_prod_type]
  apply sum_le_sum
  intro x _
  change (∑ p, Star.changeBit (maj (read T r x)) (read T r x (.inr (T.slots p)))) ≤ _
  rw [Equiv.sum_comp T.slots (fun p => Star.changeBit (maj (read T r x)) (read T r x (.inr p)))]
  exact (maj_cost _).trans (pay x)

theorem decode (h : Tally G) (g : Good G) (a : legal T F r c) :
    Star.violations F (fun x => maj (read T r x)) ≤
      Star.score (hit T F r) + ∑ x, mixed G (read T r x) := by
  exact round_cost T F r _ fun x => g _ (even_read h a x)

theorem isolated (h : Tally G) (T : Signed G k) (r : Rails n E P → ℕ) (x : Fin n)
    (hd : Served G (bit r x) (extra r x)) :
    (∑ v, if cnt T r x v true + cnt T r x v false = 0 then 1 else 0 : ℕ) ≤
      ∑ e, r (x,e) / 2 := by
  classical
  rw [sum_boole,Nat.cast_id]
  have ec : (extra r x).card ≤ ∑ e, r (x,e) / 2 := by
    rw [extra,card_filter]
    exact sum_le_sum fun e _ => by split <;> omega
  apply le_trans _ ec
  apply isolated_bound hd
  intro R sub ne
  let z (v : V) := if v ∈ R then 1 else 0
  have a := h (fun e => r (x,e)%2) z
  have b : (∑ v, G.load (fun e => r (x,e)%2) v * z v) = 0 := by
    apply sum_eq_zero
    intro v _
    by_cases u : v ∈ R
    · have eq := (mem_filter.mp (sub u)).2
      simp only [cnt,← load_add h] at eq
      have w : G.load (fun e => r (x,e)%2) v = 0 := by
        convert eq using 2
        funext e
        cases T.sign e <;> simp
      rw [w,zero_mul]
    · simp [z,u]
  rw [b,eq_comm,Nat.add_eq_zero_iff] at a
  refine ⟨ne,fun e he => ?_⟩
  simp only [bit,decide_eq_true_eq] at he
  cases e with
  | inl i =>
    have t := (sum_eq_zero_iff_of_nonneg (by intros; exact Nat.zero_le _)).mp a.1 i (mem_univ _)
    simp [he,z] at t
    exact iff_of_false t.1 t.2
  | inr p =>
    have t := (sum_eq_zero_iff_of_nonneg (by intros; exact Nat.zero_le _)).mp a.2 p (mem_univ _)
    simpa [he,z,internal] using t

end Board
