module
public import TSP.Parity.Circuit

@[expose] public section
noncomputable section
namespace Star
open Journey Finset
set_option maxHeartbeats 3500000
variable {k m n l : ℕ}

theorem vbalance (T : Template k) (a : Label k) (N : V k → Bool → ℕ) (v : V k) :
    (∑ b, loadAt T a v b * N v b) =
    (mark (first T.signs v) (first a v)).toNat * N v (first T.signs v) +
      ∑ j, (mark (rest T.signs v j) (rest a v j)).toNat * N v (rest T.signs v j) := by
  have aux (s p : Bool) :
      ((s == true) && (p == true)).toNat * N v true +
        ((s == false) && (p == false)).toNat * N v false = (mark s p).toNat * N v s := by
    cases s <;> cases p <;> simp [mark]
  rw [Fintype.sum_bool,← aux]
  simp_rw [←aux]
  simp only [loadAt,uses,count3,Fin.sum_univ_three,add_mul]
  ring

theorem per_variable (T : Template k) {a : Label k} (h : Coherent T.π a)
    (N : V k → Bool → ℕ) (P : Port k → ℕ) :
    (∑ e : Link k, single T a e * (N (src e) (polarityAt T e) +
      (match e with
       | .inl q => P q
       | .inr (.inl (b,i,j)) => N (b,i,some j) ((T.signs b).spoke i j)
       | .inr (.inr u) => N (leaf false (T.π u)) (readBit (T.signs true).stub u)))) =
    (∑ v, ∑ b, loadAt T a v b * N v b) + ∑ q, single T a (.inl q) * P q := by
  let pt (q : Port k) := single T a (.inl q) * N (c q.1 q.2) (atPort T.signs q)
  let sp (b : Bool) (i : Fin k) (j : I) :=
    single T a (.inr (.inl (b,i,j))) *
      (N (c b i) ((T.signs b).spoke i j) + N (b,i,some j) ((T.signs b).spoke i j))
  let st (b : Bool) (e : Stub k) :=
    (rail T a b e).toNat * N (leaf b e) (readBit (T.signs b).stub e)
  have at_star (b : Bool) (i : Fin k) :
      (∑ j : Option I, ∑ u, loadAt T a (b,i,j) u * N (b,i,j) u) =
      pt (b,i) + (∑ j, sp b i j) + ∑ j, ∑ r, st b (i,j,r) := by
    rw [Fintype.sum_option]
    simp only [vbalance,first,rest,pt,sp,st,c,leaf,single,atPort,rail,readBit,
      mul_add,sum_add_distrib]
    ring
  have group (b : Bool) :
      (∑ v : Fin k × Option I, ∑ t, loadAt T a (b,v) t * N (b,v) t) =
      (∑ i, pt (b,i)) + (∑ p : Fin k × I, sp b p.1 p.2) + ∑ e, st b e := by
    rw [Fintype.sum_prod_type,sum_congr rfl (fun i _ => at_star b i)]
    simp only [Fintype.sum_prod_type,sum_add_distrib]
  have pair :
      (∑ e, (rail T a true e).toNat * (N (leaf true e) (readBit (T.signs true).stub e) +
        N (leaf false (T.π e)) (readBit (T.signs true).stub e))) =
      (∑ e, st true e) + ∑ e, st false e := by
    rw [← Equiv.sum_comp T.π (st false),←sum_add_distrib]
    apply sum_congr rfl
    intro e _
    simp only [st,rail, T.common e,h e,mul_add]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have sw :
      (∑ v, ∑ b, loadAt T a v b * N v b) =
      ∑ b, ∑ v : Fin k × Option I, ∑ t, loadAt T a (b,v) t * N (b,v) t :=
    Fintype.sum_prod_type _
  rw [sw,Fintype.sum_bool,group true,group false]
  have portsum :
      (∑ q, single T a (.inl q) * (N (c q.1 q.2) (atPort T.signs q) + P q)) =
      (∑ i, pt (true,i)) + (∑ i, pt (false,i)) + ∑ q, single T a (.inl q) * P q := by
    simp only [mul_add,sum_add_distrib]
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ q, single T a (.inl q) * (N (c q.1 q.2) (atPort T.signs q) + P q)) +
    ((∑ p : Bool × Fin k × I, sp p.1 p.2.1 p.2.2) +
      (∑ e, (rail T a true e).toNat * (N (leaf true e) (readBit (T.signs true).stub e) +
        N (leaf false (T.π e)) (readBit (T.signs true).stub e)))) = _
  rw [portsum,pair]
  have s : (∑ p : Bool × Fin k × I, sp p.1 p.2.1 p.2.2) =
      (∑ p : Fin k × I, sp true p.1 p.2) + (∑ p : Fin k × I, sp false p.1 p.2) := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
  rw [s];omega

theorem rail_tally (T : Template k) (F : Formula m n k) (w : Flow n m k (l+1))
    (co : ∀ x, Coherent T.π (w.bits x)) (z : Joint n m k → ℕ) :
    ends (frame T F l).rail (fun e => rr T w e % 2) z =
    (∑ x, ∑ v, ∑ b, loadAt T (w.bits x) v b * z (node x v b)) +
      ∑ p, (singles T F w.bits p).toNat * z (literal p) := by
  let p (x : Fin n) (q : Port k) := z (literal (F.symm (x,T.slots.symm q)))
  have one (x : Fin n) :
      (∑ e, rr T w (x,e) % 2 * (z (node x (src e) (polarityAt T e)) + z (far T F x e))) =
      (∑ v, ∑ b, loadAt T (w.bits x) v b * z (node x v b)) +
        ∑ q, single T (w.bits x) (.inl q) * p x q := by
    refine Eq.trans ?_ (per_variable T (co x) (fun v b => z (node x v b)) (p x))
    apply sum_congr rfl
    intro e _
    rw [rr_mod]
    rcases e with q|⟨b,i,j⟩|e <;> rfl
  rw [ends,Fintype.sum_prod_type]
  simp only [frame]
  rw [sum_congr rfl (fun x _ => one x),sum_add_distrib]
  apply congrArg (_+·)
  let map := F.trans (Equiv.prodCongr (Equiv.refl _) T.slots)
  symm
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv map
  intro u
  change (singles T F w.bits u).toNat * z (literal u) =
    single T (w.bits (F u).1) (.inl (T.slots (F u).2)) *
    z (literal (F.symm ((F u).1,T.slots.symm (T.slots (F u).2))))
  rw [Equiv.symm_apply_apply,Prod.mk.eta,Equiv.symm_apply_apply]
  simp only [single,singles,mark]
  rw [T.polarity]
  simp [eq_comm]
end Star
