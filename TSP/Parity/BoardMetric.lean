module
public import TSP.Parity.BoardUpper

@[expose] public section
noncomputable section
namespace Board
open Journey Finset
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2048
variable {V E P : Type} {n m k l D t M H A B p q : ℕ} {G : Shape V E P}

/-- The scaled threshold is integral even when the cost per equation is fractional. -/
def Separates {X : Type} (p q H U : ℕ) (yes no : Prop) (visit : X → Prop) (pay : X → ℕ) :=
  (yes → ∃ o, visit o ∧ H * pay o ≤ U) ∧
  (no → ∀ o, visit o → p*U < q*(H*pay o)) ∧
  ∀ o, visit o → (∀ u, visit u → q * pay o ≤ p * pay u) →
    (yes → q*(H*pay o) ≤ p*U) ∧ (no → p*U < q*(H*pay o))

theorem gap {X : Type} {U : ℕ} {yes no : Prop} {visit : X → Prop} {pay : X → ℕ}
    (small : yes → ∃ o, visit o ∧ H * pay o ≤ U)
    (large : no → ∀ o, visit o → p*U < q*(H*pay o)) :
    Separates p q H U yes no visit pay := by
  refine ⟨small,large,fun o ho approx => ⟨?_,fun h => large h o ho⟩⟩
  intro h
  obtain ⟨u,hu,le⟩ := small h
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left H (approx u hu)).trans
    ((mul_left_comm H p (pay u)).trans_le (Nat.mul_le_mul_left p le))

/-- Duplicating the hub preserves both thresholds and the comparison test. (`lem:path`) -/
theorem paths {X : Type} [Nontrivial X] {d : X → X → ℕ} {x : X} {U : ℕ} {yes no : Prop}
    (hd : Metric d) (g : Separates p q H U yes no (Tour x) (fun o => fare d x o x)) :
    Separates p q H U yes no (Path (some x) none)
      (fun o => fare (terminal d x) (some x) o none) := by
  apply gap
  · intro y
    obtain ⟨o,h,c⟩ := g.1 y
    exact ⟨o.map some,(path_map _).mpr h,by rw [terminal_fare hd h]; exact c⟩
  intro n o h
  obtain ⟨u,hu,rfl⟩ := path_order h
  rw [terminal_fare hd hu]
  exact g.2.1 n u hu

variable [Fintype V] [Fintype E] [Fintype P]
theorem dimensions (l : ℕ) :
    Fintype.card (City n M l V) = 1 + (l+1)*(2*(Fintype.card V*n)+4*M) ∧
    Fintype.card (Road n M l V E P) = (Fintype.card E+Fintype.card P)*n +
      (l+1)*(2*(Fintype.card V*n)+4*M) := by
  simp only [City,Road,Site,Segment,Joint,Bundle,Rails,Fintype.card_option,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Star.I]
  constructor <;> ring

variable [DecidableEq V] [DecidableEq E] [DecidableEq P]

def Output (p q H A B l t : ℕ) (T : Signed G (2*(t*D))) (I : Star.XOR m n D) :=
  let r := l+1
  let M := 4*t*m
  let U := (A*r+B)*M
  let yes := ∃ d, r*Star.errors I d ≤ m
  let no := ∀ d, r*m ≤ 2*r*Star.errors I d + 2*m
  let d := matrix (graph T (Star.balanceXOR I t) l) (Star.rounds M r)
  let x : City n M l V := root
  Metric d ∧ Metric (terminal d x) ∧
  Fintype.card (City n M l V) ≤ 1+28*r*M ∧ 2*Fintype.card (Road n M l V E P) ≤ (51+56*r)*M ∧
  Separates p q H U yes no (Tour x) (fun o => fare d x o x) ∧
  Separates p q H U yes no (Path (some x) none) (fun o => fare (terminal d x) (some x) o none)

theorem computed (h : Tally G) (ex : Exits G) (T : Signed G k)
    (thin : ∀ b : Bool, Sparse G (fun e => T.sign e == b) (l+1) B)
    (F : Star.Formula M n k) (hv : Fintype.card V*n ≤ 12*M) (hb : 2*n*B ≤ 3*M) :
    Shortest (graph T F l) (matrix (graph T F l) (Star.rounds M (l+1))) ∧
      Metric (matrix (graph T F l) (Star.rounds M (l+1))) := by
  let d : Fin n → Bool := fun _ => false
  have v : Star.violations F d ≤ M := by
    have t : ∀ z : Star.Triple, Star.bad z ≤ 1 := by decide +kernel
    have g := sum_le_card_nsmul (univ : Finset (Fin M))
      (fun i => Star.bad (fun j => Star.lit F d (i,j))) 1 (fun i _ => t _)
    rw [card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at g
    exact g
  obtain ⟨f,eu,c⟩ := upper h ex T thin F d
  apply compute root eu
  apply c.trans
  unfold Star.rounds baseline
  nlinarith only [hb,Nat.mul_le_mul_left (l+1) hv,Nat.mul_le_mul_left (l+1) v]

theorem output {bound C : ℕ}
    (h : Tally G) (ex : Exits G) (good : Good G) (T : Signed G (2*(t*D)))
    (thin : ∀ b : Bool, Sparse G (fun e => T.sign e == b) (l+1) bound)
    (hm : 0 < 4*t*m) (I : Star.XOR m n D)
    (hv : Fintype.card V*n ≤ 12*(4*t*m)) (he : 2*(Fintype.card E+Fintype.card P)*n ≤ 51*(4*t*m))
    (hb : 2*n*bound ≤ 3*(4*t*m))
    (base : H * baseline (Fintype.card V) n (4*t*m) = A*(4*t*m))
    (joins : H * (4*(n*bound)) + 2*H*(4*t*m) ≤ B*(4*t*m))
    (loss : H * error (Fintype.card V) n (4*t*m) + 2*H*(4*t*m) ≤ C*(4*t*m))
    (sep : p*(A*(l+1)+B)+q*C < q*((A+H)*(l+1))) :
    Output p q H A B l t T I := by
  let M := 4*t*m
  let F := Star.balanceXOR I t
  let d := matrix (graph T F l) (Star.rounds M (l+1))
  let x : City n M l V := root
  obtain ⟨sh,met⟩ := computed h ex T thin F hv hb
  obtain ⟨vc,ec⟩ := dimensions (n:=n) (M:=M) (V:=V) (E:=E) (P:=P) l
  have : Nontrivial (City n M l V) := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    rw [vc]
    have : 0 < M := hm
    exact Nat.lt_add_of_pos_right (by positivity)
  have gap' : Separates p q H ((A*(l+1)+B)*M)
      (∃ a, (l+1)*Star.errors I a ≤ m)
      (∀ a, (l+1)*m ≤ 2*(l+1)*Star.errors I a + 2*m) (Tour x) (fun o => fare d x o x) := by
    apply gap
    · rintro ⟨a,u⟩
      obtain ⟨f,eu,c⟩ := upper h ex T thin F a
      obtain ⟨o,ho,co⟩ := to_tour sh x eu
      refine ⟨o,ho,(Nat.mul_le_mul_left H (co.trans c)).trans ?_⟩
      unfold F M
      rw [Star.score_balance]
      nlinarith only [joins,congrArg ((l+1)*·) base,Nat.mul_le_mul_left (8*H*t) u]
    intro no o ho
    obtain ⟨f,eu,co⟩ := to_euler sh ho
    obtain ⟨a,c⟩ := lower h good f eu
    rw [co] at c
    unfold F at c
    rw [Star.score_balance] at c
    have w : (A+H)*(l+1)*M ≤ H*fare d x o x + C*M := by
      unfold d M
      nlinarith only [loss,congrArg ((l+1)*·) base,Nat.mul_le_mul_left H c,
        Nat.mul_le_mul_left (4*H*t) (no a)]
    nlinarith only [Nat.mul_le_mul_left q w,Nat.mul_lt_mul_of_pos_right sep (show 0 < M from hm)]
  refine ⟨met,terminal_metric met x,?_,?_,gap',paths met gap'⟩
  · rw [vc]; unfold M; nlinarith only [Nat.mul_le_mul_left (l+1) hv]
  · rw [ec]; unfold M; nlinarith only [he,Nat.mul_le_mul_left (l+1) hv]

/-- For arbitrarily large repetition counts, some shape, signing and slot bijection
give the tour and prescribed path cost gaps for every nonempty input of degree `D`.
The shape supplies its own load function. The tree proofs establish `Tally` for
their witnesses to interpret `Balanced` as two incidences of each sign per vertex.
The conclusion requires neither `Tally` nor a decomposition into tree blocks. -/
def Reduction (p q H A B : ℕ) : Prop :=
  ∃ l : ℕ, 4 < l+1 ∧ ∀ D : ℕ, 0 < D → ∀ N : ℕ, ∃ t : ℕ, N < t ∧
    ∃ (V E P : Type) (_ : Fintype V) (_ : Fintype E) (_ : Fintype P)
      (_ : DecidableEq V) (_ : DecidableEq E) (_ : DecidableEq P)
      (G : Shape V E P) (T : Signed G (2*(t*D))),
      ∀ {m n : ℕ}, 0 < m → ∀ I : Star.XOR m n D, Output p q H A B l t T I

theorem separate {C : ℕ} (sep : A*p < (A+H)*q) :
    ∃ l : ℕ, 4 < l+1 ∧ p*(A*(l+1)+B)+q*C < q*((A+H)*(l+1)) := by
  let l := B*p+C*q+4
  have e : p*B+q*C < l+1 := by unfold l; nlinarith
  refine ⟨l,by unfold l; omega,?_⟩
  nlinarith only [e,Nat.mul_le_mul_right (l+1) (show A*p + 1 ≤ (A+H)*q from sep)]
end Board
