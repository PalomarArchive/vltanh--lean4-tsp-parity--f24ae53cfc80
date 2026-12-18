module
public import TSP.Parity.GraphicTest
public import TSP.Parity.TreeMetric

@[expose] public section
noncomputable section
namespace Fixture
open Finset
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 3800
variable {V E P L : Type} {n m k c r e u A B D K b M p q t d : ℕ}
  {G : Board.Shape V E P} {C : Check c e} {R : Row r u}

def GraphicOutput (C : Check c e) (R : Row r u) (p q A B D K M t : ℕ)
    [Fintype V] [Fintype E] [Fintype P] [DecidableEq V] [DecidableEq E] [DecidableEq P]
    (T : Board.Signed G (2*((2*t)*d))) (I : Star.XOR m n d) (Y N : Prop) :=
  ∃ F : Star.Formula (4*(2*t)*m) n (2*((2*t)*d)), ∃ w : Wiring T F (Couple m t),
    Routing.Aligned F (Star.balanceXOR I (2*t)) ∧ w.dup = duplication m t ∧
    w.Output C R p q A B D 2842 K
      (Routing.allowance n (2*((2*t)*d)) (block K) (4*(2*t)*m) (block K)) M Y N

def GraphicReduction (p q A B D M : ℕ) (C : Check c e) (R : Row r u) :=
  let K := precision p q 2842
  ∀ d, 0 < d → ∀ N : ℕ, ∃ t > N, ∃ V E P : Type,
    ∃ (_ : Fintype V) (_ : Fintype E) (_ : Fintype P)
      (_ : DecidableEq V) (_ : DecidableEq E) (_ : DecidableEq P)
      (G : Board.Shape V E P) (T : Board.Signed G (2*((2*t)*(d*padding K+3)))),
      ∀ {m n}, 0 < m → ∀ I : Star.XOR m n d,
      GraphicOutput C R p q A B D K M t T (cyclic I (padding K)) (yes I (2*K)) (no I (2*K))

structure GraphicData (C : Check c e) (R : Row r u) (A B D M : ℕ) where
  check : Visit C A
  row : Serve R B
  lower : Base C A
  check_joined : C.Joined (fun _ => 1)
  row_joined : R.Joined (fun _ => 1)
  check_cap : C.Cap M
  row_cap : R.Cap M
  cap : 2 ≤ M
  small : B+4 ≤ 42
  sizes : c ≤ 8 ∧ r ≤ 6 ∧ A ≤ 16
  base : D = 27921*A+(2*r+4)*2842

theorem size_bounds [Fintype V] [Fintype L] (h : GraphicData C R A B D M)
    {T : Board.Signed G k} {F : Star.Formula m n k} (w : Wiring T F L)
    (density : 2842*(Fintype.card V*n) = 27921*m) (small : 4*b ≤ m) :
    2842*baseline A (Fintype.card V*n) r m = D*m ∧
    Fintype.card (City n m c r 4 V L) ≤ 90*m ∧
    Wiring.budget A B (Fintype.card V*n) r m b ≤ 250*m := by
  have J : Fintype.card V*n ≤ 10*m := by omega
  have eq := Fintype.card_congr w.dup
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at eq
  obtain ⟨hc,hr,ha⟩ := h.sizes
  refine ⟨?_,?_,?_⟩
  · rw [h.base]
    unfold baseline
    nlinarith only [congrArg (fun z => A*z) density]
  · simp only [City,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    nlinarith only [Nat.mul_le_mul J hc,Nat.mul_le_mul_left m hr,eq,Nat.zero_le m]
  unfold Wiring.budget baseline
  nlinarith only [Nat.mul_le_mul ha J,Nat.mul_le_mul_right m hr,Nat.mul_le_mul_right m h.small,small,Nat.zero_le m]

theorem construction [Fintype V] [Fintype E] [Fintype P]
    [DecidableEq V] [DecidableEq E] [DecidableEq P] (z : GraphicData C R A B D M)
    (ratio : p*D < q*(D+2842)) (prec : K = precision p q 2842) (ht : 0 < t) (hm : 0 < m)
    (I : Star.XOR m n d) (hd : 0 < d)
    (T : Board.Signed G (2*((2*t)*(d*padding K+3))))
    (tally : Board.Tally G) (ex : Board.Exits G) (good : Board.Good G)
    (thin : ∀ b, Board.Sparse G (fun i => T.sign i == b) (block K) (2*((2*t)*(d*padding K+3))))
    (card : 2842*Fintype.card V = 18614*(2*((2*t)*(d*padding K+3))))
    (big : enough K ≤ 2*((2*t)*(d*padding K+3))) :
    GraphicOutput C R p q A B D K M t T (cyclic I (padding K)) (yes I (2*K)) (no I (2*K)) := by
  have hk : 0 < K := prec.symm ▸ Nat.zero_lt_succ _
  have bg : 0 < block K := by unfold block;omega
  obtain ⟨F,same,rows,score,lim⟩ := Routing.placement tally T bg bg thin (cyclic I (padding K))
  obtain ⟨pin⟩ := Board.sockets tally T
  let w : Wiring T F (Couple (m*padding K+n) t) := ⟨pin,duplication _ _⟩
  have mates : w.mates = Routing.duplicates (m*padding K+n) t := by rfl
  rw [← mates] at lim rows
  have pos : 0 < 4*(2*t)*(m*padding K+n) := by unfold padding;positivity
  have low := allowance F pos hk big
  have dens : 2842*(Fintype.card V*n) = 27921*(4*(2*t)*(m*padding K+n)) := by
    nlinarith only [Star.size F,congrArg (fun x => x*n) card]
  obtain ⟨base,sz,bd⟩ := size_bounds z w dens
    (le_trans (Nat.le_add_right _ 16) ((Nat.le_mul_of_pos_left _ hk).trans low))
  refine ⟨F,w,same,rfl,w.output z.check z.row tally good ex z.lower z.small z.check_joined
    z.row_joined z.check_cap z.row_cap z.cap rows lim (linked _ (by omega) same) base pos low
    sz bd ratio prec ?_⟩
  have y := repeats (K:=K) (A:=cyclic I (padding K)) score
  exact ⟨(y.1 ∘ (pad I hd).1),(y.2 ∘ (pad I hd).2)⟩

open Dense.Tree in
theorem graphic_reduction (z : GraphicData C R A B D M) (ratio : p*D < q*(D+2842)) :
    GraphicReduction p q A B D M C R := by
  let K := precision p q 2842
  obtain ⟨N,draw⟩ := Dense.graph (block K)
  intro d hd Q
  let a := N+Q+enough K+1
  let t := 1421*a
  let d' := d*padding K+3
  let k := 2*a*d'
  have ha : a ≤ k := (show a ≤ 2*a by omega).trans
    (Nat.le_mul_of_pos_right (2*a) (by unfold d';omega))
  have eq : 2*((2*t)*d') = 2842*k := by unfold t k;ring
  obtain ⟨π,hg,ht⟩ := draw k (by unfold a at *;omega)
  have paint : ∀ j, j = 2842*k → ∃ T : Board.Signed (shape π) j,
      ∀ b, Board.Sparse (shape π) (fun i => T.sign i == b) (block K) j := by
    rintro _ rfl
    obtain ⟨T⟩ := signing π
    refine ⟨T,fun b P ok dis => ?_⟩
    exact (sparse ht T b P ok dis).trans (by omega)
  obtain ⟨T,thin⟩ := paint _ eq
  have gt : Q < t := by unfold t a;omega
  refine ⟨t,gt,Vertex k,Edge k,Dense.Bill.Port k,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,shape π,T,?_⟩
  intro m n hm I
  apply construction z ratio rfl (by omega) hm I hd T (tally π) (exit π) (good hg) thin
  · rw [vertex_card,eq];ring
  · rw [eq];change enough K ≤ 2842*k;unfold a at *;omega

def data4 : GraphicData ringCheck clique 14 6 424998 4 where
  check := visit6
  row := serve4
  lower := fun _ _ _ => ring_pay
  check_joined := visit6.linked true
  row_joined := by unfold Box.Joined Box.Fixed;decide +kernel
  check_cap := ring_cap
  row_cap := cap4
  cap := by decide
  small := by decide
  sizes := by decide
  base := by decide

def data3 : GraphicData checker cubic 16 14 492208 3 where
  check := visit8
  row := serve6
  lower := fun _ _ _ => cubic_pay
  check_joined := by unfold Box.Joined Box.Fixed;decide +kernel
  row_joined := by unfold Box.Joined Box.Fixed;decide +kernel
  check_cap := check_cap
  row_cap := cap6
  cap := by decide
  small := by decide
  sizes := by decide
  base := by decide

/-- Graphic tours and paths below 30560/30357. (`prop:restricted`) -/
theorem graphic_four (p q : ℕ) (h : 30357*p < 30560*q) :
    GraphicReduction p q 14 6 424998 4 ringCheck clique :=
  graphic_reduction data4 (by omega)

/-- Subcubic graphic tours and paths below 247525/246104. (`prop:restricted`) -/
theorem graphic_three (p q : ℕ) (h : 246104*p < 247525*q) :
    GraphicReduction p q 16 14 492208 3 checker cubic :=
  graphic_reduction data3 (by omega)
end Fixture
