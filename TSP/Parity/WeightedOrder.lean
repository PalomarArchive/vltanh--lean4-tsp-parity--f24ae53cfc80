module
public import TSP.Parity.Weighted

@[expose] public section
noncomputable section
namespace Weighted
open Journey Finset
set_option maxHeartbeats 1200000

def Order {X : Type} (s t : X) (o : List X) :=
  o.Nodup ∧ s ∉ o ∧ t ∉ o ∧ ∀ v, v = s ∨ v = t ∨ v ∈ o

theorem shorten {Y : Type} {D : Y → Y → ℕ} (hd : Metric D) (s t : Y) (l : List Y) :
    ∃ r : List Y, r.Nodup ∧ s ∉ r ∧ t ∉ r ∧
      (∀ v ∈ l, v = s ∨ v = t ∨ v ∈ r) ∧ ∀ x, fare D x r t ≤ fare D x l t := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨r,n,u,v,m,c⟩ := ih
    by_cases h : a = s ∨ a = t ∨ a ∈ r
    · refine ⟨r,n,u,v,fun i hi => ?_,fun x => ?_⟩
      · rcases List.mem_cons.mp hi with rfl|hi
        · exact h
        exact m i hi
      rw [fare]
      exact (skip hd x a t r).trans (Nat.add_le_add_left (c a) _)
    push Not at h
    refine ⟨a::r,List.nodup_cons.mpr ⟨h.2.2,n⟩,by simp [Ne.symm h.1,u],
      by simp [Ne.symm h.2.1,v],?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact .inr (.inr (by simp))
      exact (m _ hi).imp_right (Or.imp_right (List.mem_cons_of_mem _))
    intro x; simp only [fare];exact Nat.add_le_add_left (c a) _

variable {X : Type} [DecidableEq X] {N L : ℕ} (e : X ≃ Fin N) {d : X → X → ℕ}

theorem project (hd : Metric d) (x y : X) (r : List (X × X)) (o : Order (x,x) (x,y) r) :
    ∃ l, Tour x l ∧ L * fare d x l x ≤ fare (distance e L d) (x,x) r (x,y) := by
  have lower (r : List (X × X)) (a : X × X) :
      L * fare d a.1 (r.map Prod.fst) x ≤ fare (distance e L d) a r (x,y) := by
    induction r generalizing a with
    | nil => exact Nat.le_add_right _ _
    | cons b l ih =>
      simp only [List.map_cons,fare,mul_add]
      exact Nat.add_le_add (Nat.le_add_right _ _) (ih b)
  obtain ⟨l,n,h,m,c⟩ := shortcut hd x (r.map Prod.fst)
  refine ⟨l,⟨n,h,fun z => ?_⟩,(Nat.mul_le_mul_left L (c x)).trans (lower r (x,x))⟩
  rcases o.2.2.2 (z,x) with p|p|p
  · exact .inl (congrArg Prod.fst p)
  · exact .inl (congrArg Prod.fst p)
  exact m z (List.mem_map.mpr ⟨_,p,rfl⟩)

theorem toll (x i y j : X) : distance e L d (x,i) (y,j) ≤ L*d x y + 4*N := by
  simp only [distance]
  have := small e i j
  have := small e i y
  have := small e j x
  split <;> omega

theorem row_cost (hd : Metric d) (x : X) (w : List X) (i : X) :
    fare (distance e L d) (x,i) (w.map (Prod.mk x)) (x,x) ≤ (w.length+1)*N := by
  have u (a b : X) : distance e L d (x,a) (x,b) ≤ N := by
    simpa [distance,(hd.1 x x).mpr rfl] using small e a b
  induction w generalizing i with
  | nil => simpa [fare] using u i x
  | cons b w ih =>
    simp only [List.length_cons,List.map_cons,fare,add_mul,one_mul]
    have := ih b
    have := u i b
    rw [add_mul,one_mul] at *
    omega

variable [Fintype X]
def visit (x : X) : List X → List (X × X)
  | [] => univ.toList.map (Prod.mk x) ++ [(x,x)]
  | y :: l => univ.toList.map (Prod.mk x) ++ (x,x) :: (y,y) :: visit y l

omit [DecidableEq X] in
theorem mem (x : X) (l : List X) (a b : X) (h : a = x ∨ a ∈ l) : (a,b) ∈ visit x l := by
  induction l generalizing x with
  | nil => simp_all [visit]
  | cons y l ih =>
    rw [visit]
    rcases h with rfl|h
    · simp
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih y (List.mem_cons.mp h))))

theorem price (hd : Metric d) (x y z : X) (l : List X) :
    fare (distance e L d) (x,x) (visit x l) (y,z) ≤
      L * fare d x l y + (l.length+1)*((N+1)*N+4*N) := by
  have sz : (univ : Finset X).toList.length = N := by
    rw [length_toList,card_univ,Fintype.card_congr e,Fintype.card_fin]
  induction l generalizing x with
  | nil =>
    rw [visit,fare_cat]
    have b := row_cost (L:=L) e hd x univ.toList x
    rw [sz] at b
    have := toll (L:=L) (d:=d) e x x y z
    simp only [List.length_nil,zero_add,one_mul,fare]; omega
  | cons a l ih =>
    rw [visit,fare_cat]; simp only [fare,List.length_cons]; rw [mul_add L,add_mul _ 1,one_mul]
    have b := row_cost (L:=L) e hd x univ.toList x
    rw [sz] at b
    have := toll (L:=L) (d:=d) e x x a a
    have := ih a
    omega

def extra (n : ℕ) := (n+1)*((n+1)*n+4*n)

theorem lift (hd : Metric d) (x y : X) (l : List X) (o : Tour x l) :
    ∃ r, Order (x,x) (x,y) r ∧ fare (distance e L d) (x,x) r (x,y) ≤ L*fare d x l x + extra N := by
  obtain ⟨r,n,u,v,m,c⟩ := shorten (metric (L:=L) e hd) (x,x) (x,y) (visit x l)
  refine ⟨r,⟨n,u,v,fun z => m z (mem x l z.1 z.2 (o.2.2 z.1))⟩,(c _).trans ?_⟩
  apply (price e hd x x y l).trans
  have := o.1.length_le_card
  rw [Fintype.card_congr e,Fintype.card_fin] at this
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right this 1)) _
end Weighted
