module
public import TSP.Parity.Shortcut
public import TSP.Parity.Network

@[expose] public section
noncomputable section
namespace Journey
open Finset Star
set_option maxHeartbeats 2000000
variable {X R B : Type} {l : ℕ}

def counts (r : R → ℕ) (c : B → Fin (l+1) → ℕ) : Segment R B l → ℕ :=
  Sum.elim r fun p => c p.1 p.2

variable [Fintype R] [Fintype B]
variable {M : Mesh X R B} {r : R → ℕ} {c : B → Fin (l+1) → ℕ}

theorem outlay (M : Mesh X R B) (r : R → ℕ) (c : B → Fin (l+1) → ℕ) :
    spend (subdivide M l) (counts r c) = spend M.rail r +
      ∑ b, (∑ i, c b i) * M.path.w b := by
  rw [spend,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [counts,subdivide,Sum.elim_inl,Sum.elim_inr,sum_mul,spend]

theorem tally (M : Mesh X R B) (r : R → ℕ) (c : B → Fin (l+1) → ℕ)
    (z : Site X B l → ℕ) :
    ends (subdivide M l) (counts r c) z =
      ends M.rail r (z ∘ Sum.inl) +
      (∑ b, (c b 0 * z (.inl (M.path.a b)) + c b (Fin.last l) * z (.inl (M.path.b b)))) +
      ∑ b, ∑ j : Fin l, (c b j.castSucc + c b j.succ) * z (.inr (b,j)) := by
  rw [ends,Fintype.sum_sum_type,Fintype.sum_prod_type,add_assoc,← sum_add_distrib]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro b _
  simp only [counts,subdivide,Sum.elim_inr,mul_add, sum_add_distrib,add_mul]
  rw [Fin.sum_univ_succ (fun i => c b i * z (before (M.path.a b) b i)),
      Fin.sum_univ_castSucc (fun i => c b i * z (after (M.path.b b) b i))]
  simp only [before,after,Fin.cases_zero,Fin.cases_succ,Fin.lastCases_last,Fin.lastCases_castSucc]
  omega

theorem parity_chain (h : Euler (subdivide M l) (counts r c)) (b : B) (i : Fin (l+1)) :
    c b i % 2 = c b 0 % 2 := by
  classical
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    let z : Site X B l → ℕ := Sum.elim (fun _ => 0) (fun p => if p = (b,j) then 1 else 0)
    have u := h.1 z
    rw [tally] at u
    simp [ends,z,mul_ite,ite_and] at u
    omega

theorem base_parity (M : Mesh X R B) (r : R → ℕ) (c : B → Fin (l+1) → ℕ)
    (same : ∀ b i, c b i % 2 = c b 0 % 2) (z : Site X B l → ℕ) :
    ends (subdivide M l) (counts r c) z % 2 =
    (ends M.rail (fun e => r e % 2) (z ∘ Sum.inl) +
      ends M.path (fun b => c b 0 % 2) (z ∘ Sum.inl)) % 2 := by
  have rail : ends M.rail r (z ∘ Sum.inl) % 2 =
      ends M.rail (fun e => r e % 2) (z ∘ Sum.inl) % 2 := by
    unfold ends
    rw [sum_nat_mod, sum_nat_mod _ _ (fun e => r e % 2 * _)]
    exact congrArg (· % 2) (sum_congr rfl (fun e _ => Nat.mod_mul_mod _ _ _ |>.symm))
  have path :
      (∑ b, (c b 0 * z (.inl (M.path.a b)) + c b (Fin.last l) * z (.inl (M.path.b b)))) % 2 =
      ends M.path (fun b => c b 0 % 2) (z ∘ Sum.inl) % 2 := by
    unfold ends
    rw [sum_nat_mod, sum_nat_mod _ _ (fun b => c b 0 % 2 * _)]
    apply congrArg (· % 2)
    apply sum_congr rfl
    intro b _
    simp only [Function.comp_apply,mul_add]
    rw [Nat.add_mod,Nat.add_mod (c b 0 % 2 * _) (c b 0 % 2 * _), Nat.mod_mul_mod,
      Nat.mul_mod (c b (Fin.last l)),same]
    simp [Nat.mul_mod]
  have inn : (∑ b, ∑ j : Fin l, (c b j.castSucc + c b j.succ) * z (.inr (b,j))) % 2 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_sum fun b _ => dvd_sum fun i _ => dvd_mul_of_dvd_left
      (Nat.dvd_of_mod_eq_zero (by have := same b i.castSucc; have := same b i.succ;omega)) _
  rw [tally]
  omega

omit [Fintype R] [Fintype B] in
theorem before_color (u : X) (b : B) (i : Fin (l+1)) (z : Site X B l → Bool)
    (f : ℕ → Bool) (hu : z (.inl u) = f 0)
    (hi : ∀ j : Fin l, z (.inr (b,j)) = f (j.val+1)) :
    z (before u b i) = f i.val := by
  cases i using Fin.cases
  · exact hu
  exact hi _

omit [Fintype R] [Fintype B] in
theorem after_color (v : X) (b : B) (i : Fin (l+1)) (z : Site X B l → Bool)
    (f : ℕ → Bool) (hv : z (.inl v) = f (l+1))
    (hi : ∀ j : Fin l, z (.inr (b,j)) = f (j.val+1)) :
    z (after v b i) = f (i.val+1) := by
  cases i using Fin.lastCases with
  | last => simpa [after] using hv
  | cast j => simpa [after] using hi j

theorem connected_chain (h : Euler (subdivide M l) (counts r c)) (b : B)
    (i j : Fin (l+1)) (hi : c b i = 0) (hj : c b j = 0) : i = j := by
  classical
  suffices ∀ u v : Fin (l+1), c b u = 0 → c b v = 0 → u < v → False by
    rcases lt_trichotomy i j with a|a|a
    · exact False.elim (this i j hi hj a)
    · exact a
    exact False.elim (this j i hj hi a)
  intro u v hu hv lt
  let f (d : B) (n : ℕ) := decide (b = d ∧ u.val < n ∧ n ≤ v.val)
  let z : Site X B l → Bool := Sum.elim (fun _ => false) fun p => f p.1 (p.2.val+1)
  have ok (e) (he : 0 < counts r c e) : z ((subdivide M l).a e) = z ((subdivide M l).b e) := by
    rcases e with e|⟨d,a⟩
    · rfl
    change z (before (M.path.a d) d a) = z (after (M.path.b d) d a)
    rw [before_color _ _ _ z (f d) (by simp [z,f]) (fun _ => rfl),
        after_color _ _ _ z (f d) (by simp [z,f];omega) (fun _ => rfl)]
    change 0 < c d a at he
    by_cases e : b = d
    · subst d
      have nu : a ≠ u := by rintro rfl;omega
      have nv : a ≠ v := by rintro rfl;omega
      simp [f]
      simp only [show u < a ↔ u ≤ a by omega,show a ≤ v ↔ a < v by omega]
    simp [f,e]
  let w : Fin l := ⟨u.val,by omega⟩
  have t := h.2 z ok (.inl (M.path.a b)) (.inr (b,w))
  simp [z,f,w] at t
  omega

def canon (h : Euler (subdivide M l) (counts r c)) (b : B) : Chain (l+1) :=
  ⟨c b,c b 0 % 2,by omega,parity_chain h b,connected_chain h b⟩
end Journey
