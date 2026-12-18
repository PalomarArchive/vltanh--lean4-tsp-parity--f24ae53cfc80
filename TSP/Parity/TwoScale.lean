module
public import TSP.Parity.JumpGap
public import TSP.Rescale

@[expose] public section
noncomputable section
namespace Fixture
open Journey Weighted
set_option maxHeartbeats 1800000
variable {X : Type} [DecidableEq X] {cost : X → X → ℕ} {c d b q r K D m : ℕ} {Y N : Prop}

def stretch (cost : X → X → ℕ) (c d : ℕ) (x y : X) :=
  if x = y then 0 else c*cost x y + d

theorem stretched (metric : Metric cost) (hc : 0 < c) (d : ℕ) :
    Metric (stretch cost c d) := by
  refine ⟨fun x y => ?_,fun x y => ?_,fun x y z => ?_⟩
  · by_cases h : x = y
    · simp [stretch,h]
    have u := mt ((metric.1 x y).mp) h
    simp [stretch,h,u,hc.ne']
  · simp only [stretch,metric.2.1 x y,eq_comm (a:=x) (b:=y)]
  by_cases a : x = y
  · subst x; exact Nat.le_add_left _ _
  by_cases b : y = z
  · subst z; exact Nat.le_add_right _ _
  simp only [stretch,a,b,↓reduceIte]
  split <;> nlinarith [Nat.mul_le_mul_left c (metric.2.2 x y z)]

theorem scale_price (metric : Metric cost) (c d : ℕ) {x y : X} {l : List X}
    (nd : (x::l).Nodup) (v : y ∉ l) (ne : l = [] → x ≠ y) :
    fare (stretch cost c d) x l y = c * fare cost x l y + d * (l.length+1) ∧
    l.length+1 ≤ fare cost x l y := by
  induction l generalizing x with
  | nil =>
    have h := ne rfl
    have := mt ((metric.1 x y).mp) h
    simp [fare,stretch,h];omega
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons,not_or] at v a
    obtain ⟨h,t⟩ := ih b v.2 (fun _ => Ne.symm v.1)
    have := mt ((metric.1 x i).mp) a.1
    rw [fare,fare,h,stretch,ite_eq_right a.1,List.length_cons]
    exact ⟨by ring,by omega⟩

variable [Fintype X]
theorem priced (metric : Metric cost) (size : 3 ≤ Fintype.card X) (c d : ℕ) {x y : X} {l : List X}
    (ord : Order x y l) :
    let len := if x = y then Fintype.card X else Fintype.card X - 1
    fare (stretch cost c d) x l y = c * fare cost x l y + d * len ∧ len ≤ fare cost x l y := by
  have nd := List.nodup_cons.mpr (And.intro ord.2.1 ord.1)
  have e : (if x = y then Fintype.card X else Fintype.card X - 1) = l.length+1 := by
    split
    · rename_i h
      subst y
      have a : (x::l).toFinset = Finset.univ := Finset.eq_univ_of_forall fun i =>
        List.mem_toFinset.mpr (List.mem_cons.mpr ((order_tour.mp ord).2.2 i))
      rw [← Finset.card_univ,← a,List.toFinset_card_of_nodup nd,List.length_cons]
    rename_i h
    have nl : (y::x::l).Nodup := List.nodup_cons.mpr ⟨by simp [Ne.symm h,ord.2.2.1],nd⟩
    have a : (y::x::l).toFinset = Finset.univ := Finset.eq_univ_of_forall fun i => by
      simp [or_left_comm (a:=i = y),ord.2.2.2 i]
    rw [← Finset.card_univ,← a,List.toFinset_card_of_nodup nl,List.length_cons,List.length_cons]
    omega
  dsimp only
  rw [e]
  apply scale_price metric c d nd ord.2.2.1
  intro a h
  simp [h,a] at e
  omega

def Sharp (cost : X → X → ℕ) (c d : ℕ) :=
  ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
    2*(c+d)*cost x z ≤ (2*c+d)*(cost x y + cost y z)

/-- Preserve the decision test under the strengthened triangle inequality. (`prop:restricted`) -/
theorem scaled_test (hc : 0 < c)
    (h : PairTest (q*c+r*(c+d)) (q*c) D b K m Y N cost) :
    let f := stretch cost c d
    Metric f ∧ Sharp f c d ∧ Degree f (c+d) b ∧
    ∀ x y l, Order x y l →
      (∀ u, Order x y u → q * fare f x l y ≤ (q+r) * fare f x u y) →
      (Y → q*c*(K*1*4*fare cost x l y) ≤ (q*c+r*(c+d))*((K*D+2*1)*m)) ∧
      (N → (q*c+r*(c+d))*((K*D+2*1)*m) < q*c*(K*1*4*fare cost x l y)) := by
  obtain ⟨hd,short,degree,_,size,test⟩ := h
  refine ⟨stretched hd hc _,?_,?_,?_⟩
  · intro x y z a b u
    simp only [stretch,a,b,u,↓reduceIte]
    apply TSP.Rescale.sharpened
    · exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (mt (hd.1 x y).mp a))) _
    · exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (mt (hd.1 y z).mp b))) _
    exact Nat.add_le_add_right (by rw [mul_comm 2];exact Nat.mul_le_mul_left _ (short _ _)) _
  · intro x
    obtain ⟨A,a,b⟩ := degree x
    refine ⟨A,a,fun y e => b y ?_⟩
    unfold stretch at e
    split at e
    · omega
    exact Nat.eq_of_mul_eq_mul_left hc (by rw [mul_one];omega)
  intro x y l ord approx
  apply (test x y).2.2 l ord
  intro u hu
  have a := approx u hu
  rw [(priced hd size c d ord).1,(priced hd size c d hu).1] at a
  exact TSP.Rescale.from_rescaled _ _ _ _ _ _ _ (priced hd size c d hu).2 a
end Fixture
