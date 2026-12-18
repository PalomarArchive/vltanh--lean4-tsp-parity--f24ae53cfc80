module
public import TSP.Parity.UnitNet

@[expose] public section
noncomputable section
namespace UnitNet
open Finset Journey
set_option maxHeartbeats 1400000
variable {X E : Type} [DecidableEq X] [DecidableEq E] [Fintype E]
  {G : Net X E} {f g : E → ℕ} {U W : Finset X} {x y : X}

theorem inside (w : Walk G x y g W) (v : X) (hv : v ∈ W) (a : v ≠ x) (b : v ≠ y) :
    2 ≤ deg G g v := by
  obtain ⟨u,t,S,R,p,q,e,_⟩ := w.cut v hv
  have l : deg G u v % 2 = 1 := by
    simpa [deg,pt,Ne.symm a] using p.parity (fun i => pt i v)
  have r : deg G t v % 2 = 1 := by
    simpa [deg,pt,Ne.symm b] using q.parity (fun i => pt i v)
  rw [← e,deg_add]; omega

omit [Fintype E] in
theorem extend (w : Walk G x y g W) (sub : g ≤ f)
    {e : E} (h : 0 < f e) {v : X} (out : v ∉ W)
    (pos : (G.a e = y ∧ G.b e = v) ∨ (G.b e = y ∧ G.a e = v)) :
    Walk G x v (g+unit e) (insert v W) ∧ g+unit e ≤ f := by
  have unseen : g e = 0 := by
    by_contra! n
    obtain ⟨a,b⟩ := w.used (Nat.pos_of_ne_zero n)
    rcases pos with ⟨_,rfl⟩|⟨_,rfl⟩ <;> contradiction
  refine ⟨?_,?_⟩
  · have a := w.mem.2
    rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · convert w.cat (.edge e) using 1
      ext i; simp; grind
    convert w.cat (Walk.edge e).rev using 1
    ext i; simp; grind
  intro i
  have := sub i
  rw [Pi.add_apply,unit]
  split
  · subst i; rw [unseen];exact h
  omega

theorem piece (unitCost : ∀ e, G.w e = 1) (small : ∀ x, deg G f x ≤ 2)
    (ne : U.Nonempty) (closed : Closed G f U) :
    ∃ S ⊆ U, S.Nonempty ∧ Closed G f S ∧ ∃ x y, Covers (two G) x y S (S.card-1) := by
  classical
  let paths := U.powerset.filter fun S => ∃ x y g, Walk G x y g S ∧ g ≤ f ∧ spend G g + 1 = S.card
  obtain ⟨a,ha⟩ := ne
  have n : paths.Nonempty := ⟨{a},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),
    a,a,0,.stay _,fun _ => Nat.zero_le _,by simp [spend]⟩⟩
  obtain ⟨S,r,maximal⟩ := exists_max_image paths card n
  obtain ⟨s,x,y,g,w,le,c⟩ := mem_filter.mp r
  have sub := mem_powerset.mp s
  refine ⟨S,sub,⟨x,w.mem.1⟩,?_,x,y,by rw [← c,Nat.add_sub_cancel];exact (quote w).1⟩
  intro e he
  have side (u v : X) (pos : (G.a e = u ∧ G.b e = v) ∨ (G.b e = u ∧ G.a e = v))
      (hu : u ∈ S) : v ∈ S := by
    by_contra out
    have mem : v ∈ U := by
      rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (closed e he).mp (sub hu)
      exact (closed e he).mpr (sub hu)
    have endpt : u = x ∨ u = y := by
      by_contra! dif
      have un : g e = 0 := by
        by_contra! non
        have t := w.used (Nat.pos_of_ne_zero non)
        rcases pos with ⟨_,rfl⟩|⟨_,rfl⟩ <;> tauto
      have p : g+unit e ≤ f := by
        intro i
        have := le i
        rw [Pi.add_apply,unit]
        split
        · subst i; rw [un];exact he
        omega
      have z := (deg_le G p u).trans (small u)
      rw [deg_add,deg_edge] at z
      have := inside w u hu dif.1 dif.2
      rcases pos with ⟨a,_⟩|⟨a,_⟩ <;> simp [pt,a] at z <;> omega
    have more : insert v S ∈ paths := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset mem sub),?_⟩
      have h : spend G (g+unit e) + 1 = (insert v S).card := by
        rw [spend_add,spend_unit,unitCost,card_insert_of_notMem out,c]
      rcases endpt with rfl|rfl
      · exact ⟨_,_,_,(extend w.rev le he out pos).1,(extend w.rev le he out pos).2,h⟩
      exact ⟨_,_,_,(extend w le he out pos).1,(extend w le he out pos).2,h⟩
    have := maximal _ more
    rw [card_insert_of_notMem out] at this
    omega
  exact ⟨side _ _ (.inl ⟨rfl,rfl⟩),side _ _ (.inr ⟨rfl,rfl⟩)⟩

theorem cover (unitCost : ∀ e, G.w e = 1) (small : ∀ x, deg G f x ≤ 2)
    (U : Finset X) (closed : Closed G f U) :
    ∃ A : Finset (Finset X), (∀ S ∈ A, S ⊆ U ∧ S.Nonempty ∧ Closed G f S) ∧
      (A : Set (Finset X)).PairwiseDisjoint id ∧
      ∀ x y, Covers (two G) x y U (U.card + A.card + 2) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,by simp,by simp [Set.PairwiseDisjoint,Set.Pairwise],
        fun x y => ⟨[],by simp,by simpa [fare] using bounded G x y⟩⟩
    obtain ⟨S,sub,sn,cl,x,y,c⟩ := piece unitCost small ne closed
    have diff : U \ S ⊂ U := by
      refine ⟨sdiff_subset,fun h => ?_⟩
      obtain ⟨a,m⟩ := sn
      exact (mem_sdiff.mp (h (sub m))).2 m
    obtain ⟨A,ha,sep,cov⟩ := ih _ diff fun e he => by
      simp only [mem_sdiff,closed e he,cl e he]
    have apart (R : Finset X) (h : R ∈ A) : Disjoint R S :=
      disjoint_left.mpr fun _ a b => (mem_sdiff.mp ((ha R h).1 a)).2 b
    have fresh : S ∉ A := fun h => sn.ne_empty (disjoint_self.mp (apart S h))
    refine ⟨insert S A,?_,?_,?_⟩
    · intro R h
      rcases mem_insert.mp h with rfl|m
      · exact ⟨sub,sn,cl⟩
      exact ⟨(ha R m).1.trans sdiff_subset,(ha R m).2⟩
    · intro R h Q v ne
      rcases mem_insert.mp h with rfl|hh <;> rcases mem_insert.mp v with rfl|vv
      · exact False.elim (ne rfl)
      · exact (apart _ vv).symm
      · exact apart _ hh
      exact sep hh vv ne
    intro i j
    have step : Covers (two G) i x ∅ 2 := ⟨[],by simp,bounded G _ _⟩
    have h := covers_cat (covers_cat step c) (cov y j)
    rw [empty_union,union_sdiff_self_eq_union,union_eq_right.mpr sub] at h
    rw [card_insert_of_notMem fresh]
    convert h using 1
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    have := card_pos.mpr sn
    omega

variable [Fintype X]
theorem upper {b : ℕ} (unitCost : ∀ e, G.w e = 1) (small : ∀ x, deg G f x ≤ 2)
    (pack : Limited G f b) (x : X) :
    ∃ l, Tour x l ∧ fare (two G) x l x ≤ Fintype.card X + b + 2 := by
  obtain ⟨A,h,d,c⟩ := cover unitCost small univ (fun _ _ => by simp)
  obtain ⟨l,v,t⟩ := c x x
  have size := pack A (fun S u => (h S u).2) d
  obtain ⟨r,n,m,u,z⟩ := shortcut (metric G) x l
  rw [card_univ] at t
  refine ⟨r,⟨n,m,fun i => ?_⟩,(z x).trans (t.trans (by omega))⟩
  rcases v i (mem_univ _) with a|a|a
  · exact .inl a
  · exact .inl a
  exact u _ a
end UnitNet
