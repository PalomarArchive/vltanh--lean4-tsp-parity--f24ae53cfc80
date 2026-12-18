module
public import TSP.Parity.BoardMesh
public import TSP.Parity.BoardService

@[expose] public section
noncomputable section
namespace Board
open Journey Finset
set_option maxHeartbeats 1800000
variable {V E P : Type} {n m k l : ℕ} {G : Shape V E P}
variable [Fintype V] [Fintype E] [Fintype P]
variable {T : Signed G k} {F : Star.Formula m n k} {r : Rails n E P → ℕ}
  {c : Bundle n m V → Star.Chain (l+1)}

theorem bit_eq (u : ℕ) : (decide (u % 2 = 1)).toNat = u % 2 := by
  by_cases h : u%2 = 1 <;> simp [h]; omega

theorem rail_sum (h : Tally G) (T : Signed G k) (F : Star.Formula m n k)
    (r : Rails n E P → ℕ) (l : ℕ) (z : Joint n m V → ℕ) :
    ends (frame T F l).rail (fun e => r e % 2) z =
      (∑ x, ∑ v, ∑ b, cnt T r x v b * z (node x v b)) +
      (∑ p, (hit T F r p).toNat * z (literal p)) := by
  have one (x : Fin n) :
      (∑ e, r (x,e) % 2 * (z (beginAt T x e) + z (far T F x e))) =
        (∑ v, ∑ b, cnt T r x v b * z (node x v b)) +
        ∑ p, r (x,.inr p) % 2 * z (literal (F.symm (x,T.slots.symm p))) := by
    rw [Fintype.sum_sum_type, sum_comm (s:=univ (α:=V)),Fintype.sum_bool]
    unfold cnt
    rw [h,h,add_add_add_comm,add_assoc,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i _
      cases a : T.sign (.inl i) <;> simp [beginAt,far,a]
    apply sum_congr rfl
    intro p _
    cases a : T.sign (.inr p) <;> simp [beginAt,far,a,mul_add]
  rw [ends,Fintype.sum_prod_type]
  change (∑ x, ∑ e, r (x,e) % 2 * (z (beginAt T x e) + z (far T F x e))) = _
  simp_rw [one]
  rw [sum_add_distrib]
  apply congrArg (_ + ·)
  let e := F.trans (Equiv.prodCongr (Equiv.refl _) T.slots)
  rw [← Fintype.sum_prod_type' (fun x p => r (x,.inr p) % 2 * z (literal (F.symm (x,T.slots.symm p)))),
    ← Equiv.sum_comp e]
  simp [e,hit,bit,bit_eq]

def degree (T : Signed G k) (F : Star.Formula m n k) (r : Rails n E P → ℕ)
    (c : Bundle n m V → Star.Chain (l+1)) : Joint n m V → ℕ
  | none => ∑ i, (c (.inr (.inr i))).bit
  | some (.inl (x,v,b)) => (c (.inl (x,v,true))).bit + (c (.inl (x,v,false))).bit + cnt T r x v b
  | some (.inr (.inl p)) => (c (.inr (.inl p))).bit + (hit T F r p).toNat
  | some (.inr (.inr i)) => (c (.inr (.inr i))).bit + ∑ j, (c (.inr (.inl (i,j)))).bit

theorem total (h : Tally G) (T : Signed G k) (F : Star.Formula m n k) (r : Rails n E P → ℕ)
    (c : Bundle n m V → Star.Chain (l+1)) (z : Joint n m V → ℕ) :
    ends (frame T F l).rail (fun e => r e % 2) z +
      ends (frame T F l).path (fun b => (c b).bit) z = ∑ j, degree T F r c j * z j := by
  rw [rail_sum h,ends,Fintype.sum_option]
  simp only [frame,pathStart,pathEnd,degree,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,mul_add,add_mul,sum_mul,sum_add_distrib,node,center,literal]
  ring

theorem even_iff (h : Tally G) :
    EvenBase (frame T F l) r c ↔ legal T F r c := by
  classical
  unfold EvenBase
  simp_rw [total h]
  constructor
  · intro u
    have atj (j : Joint n m V) : degree T F r c j % 2 = 0 := by
      simpa [mul_ite] using u (fun i => if i = j then 1 else 0)
    refine ⟨fun x v b => atj (node x v b),fun p => ?_,fun i => ?_⟩
    · have t := atj (literal p)
      simp only [literal,degree] at t
      have := (c (.inr (.inl p))).small
      have := Bool.toNat_le (hit T F r p)
      omega
    have t := atj (center i)
    simp only [center,degree] at t
    have := (c (.inr (.inr i))).small
    omega
  intro u z
  have other (b : Bundle n m V) : degree T F r c (some b) % 2 = 0 := by
    rcases b with ⟨x,v,b⟩|p|i
    · exact u.1 x v b
    · simp only [degree,u.2.1]; omega
    simp only [degree,u.2.2]; omega
  have even (z : Joint n m V → ℕ) :
      (∑ b, degree T F r c (some b) * z (some b)) % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_sum fun b _ =>
      dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (other b)) _)
  have a := total h T F r c (fun _ => 1)
  rw [Fintype.sum_option] at a
  simp only [ends,← sum_mul, mul_one] at a
  have w := even fun _ => 1
  simp only [mul_one] at w
  have n : degree T F r c none % 2 = 0 := by omega
  rw [Fintype.sum_option,Nat.add_mod,even,Nat.mul_mod,n]
  simp

theorem cost_eq (h : Tally G) :
    spend (graph T F l) (counts r (fun b => (c b).mult)) = cost T F r c := by
  have a := rail_sum h T F r l (fun _ => 1)
  simp only [ends,Fintype.sum_bool,mul_one,← sum_mul] at a
  have rails : spend (frame T F l).rail r =
      (l+1)*((∑ x, ∑ v, (cnt T r x v true + cnt T r x v false)) +
        ∑ p, (hit T F r p).toNat) + 4*(l+1) * ∑ e, r e / 2 := by
    rw [← a, sum_mul,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    change r e * (2*(l+1)) = _
    nlinarith only [congrArg (fun i => i*(l+1)) (Nat.mod_add_div (r e) 2)]
  rw [graph,outlay,rails]
  simp only [cost,frame,pathWeight,Star.lengthPaid,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool, sum_add_distrib, mul_one,← mul_sum,← sum_mul]
  ring

omit [Fintype V] in
theorem served_of_joined (h : Joined (frame T F l) r c) :
    ∀ x, Served G (bit r x) (extra r x) := by
  classical
  intro x R cl
  by_contra! bad
  let z : Joint n m V → Bool
    | some (.inl (y,v,_)) => decide (y = x ∧ v ∈ R)
    | _ => false
  have rail (e : Rails n E P) (he : 0 < r e) :
      z ((frame T F l).rail.a e) = z ((frame T F l).rail.b e) := by
    rcases e with ⟨y,e⟩
    by_cases eq : y = x
    · subst y
      have inside : internal G e R := by
        by_cases u : r (x,e) % 2 = 1
        · exact cl.2 e (decide_eq_true u)
        exact bad e (mem_filter.mpr ⟨mem_univ _,by omega⟩)
      cases e <;> simp only [internal] at inside <;>
        simp [frame,beginAt,far,node,literal,z,inside]
    cases e <;> simp [frame,beginAt,far,node,literal,z,eq]
  have paths (b : Bundle n m V) (_ : Star.Whole (c b)) :
      z ((frame T F l).path.a b) = z ((frame T F l).path.b b) := by
    rcases b with ⟨x,v,d⟩|p|i <;> rfl
  obtain ⟨v,hv⟩ := cl.1
  have := h z rail paths (node x v true) none
  simp [node,z,hv] at this

theorem joined_of_served (h : ∀ x, Served G (bit r x) (extra r x))
    (hc : ∀ b, Star.Whole (c b)) : Joined (frame T F l) r c := by
  classical
  intro z rail path
  have center_eq (i : Fin m) : z (center i) = z none := path (.inr (.inr i)) (hc _)
  have literal_eq (p : Fin m × Star.I) : z (literal p) = z none :=
    (path (.inr (.inl p)) (hc _)).trans (center_eq p.1)
  have node_eq (x : Fin n) (v : V) (b : Bool) : z (node x v b) = z (node x v false) := by
    cases b
    · rfl
    exact path (.inl (x,v,true)) (hc _)
  have const (j : Joint n m V) : z j = z none := by
    rcases j with _|⟨⟨x,v,b⟩⟩|⟨p⟩|⟨i⟩
    · rfl
    · let R := univ.filter fun u => z (node x u false) ≠ z none
      have inside (e : E ⊕ P) (he : 0 < r (x,e)) : internal G e R := by
        have p : z (beginAt T x e) = z (far T F x e) := rail (x,e) he
        cases e with
        | inl i =>
          simp only [beginAt,far,node_eq x _ (T.sign _)] at p
          simp [internal,R,p]
        | inr i =>
          simp only [beginAt,far,node_eq x _ (T.sign _),literal_eq] at p
          simp [internal,R,p]
      change z (node x v b) = z none
      rw [node_eq]
      by_contra hne
      have closed : Closed G (bit r x) R := by
        refine ⟨⟨v,mem_filter.mpr ⟨mem_univ _,hne⟩⟩, fun e he => inside e ?_⟩
        simp [bit] at he
        omega
      obtain ⟨e,mem,out⟩ := h x R closed
      have := (mem_filter.mp mem).2
      exact out (inside e (by omega))
    · exact literal_eq _
    · exact center_eq _
  exact fun i j => (const i).trans (const j).symm
end Board
