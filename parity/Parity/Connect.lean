module
public import Parity.Components

@[expose] public section
noncomputable section
namespace Star
open Finset
set_option maxHeartbeats 3000000
variable {k : ℕ} {T : Template k} {a : Label k}

abbrev Link (k : ℕ) := Port k ⊕ (Bool × Fin k × I) ⊕ Stub k
def src : Link k → V k
  | .inl (b,i) => c b i
  | .inr (.inl (b,i,_)) => c b i
  | .inr (.inr e) => leaf true e
def dst (T : Template k) : Link k → Option (V k)
  | .inl _ => none
  | .inr (.inl (b,i,j)) => some (b,i,some j)
  | .inr (.inr e) => some (leaf false (T.π e))
def chosen (T : Template k) (a : Label k) : Link k → Prop
  | .inl (b,i) => (T.signs b).port i = (a b).port i
  | .inr (.inl (b,i,j)) => (T.signs b).spoke i j = (a b).spoke i j
  | .inr (.inr e) => rail T a true e = true
def internal (T : Template k) (e : Link k) (R : Region k) :=
  src e ∈ R ↔ ∃ w ∈ R, dst T e = some w

theorem closed_iff (T : Template k) (a : Label k) (R : Region k) :
    Closed T a R ↔ R.Nonempty ∧ ∀ e, chosen T a e → internal T e R := by
  constructor
  · rintro ⟨n,p,s,t⟩
    refine ⟨n,?_⟩
    rintro (⟨b,i⟩|⟨b,i,j⟩|e) h
    · simpa [internal,src,dst] using p b i h
    · simpa [internal,src,dst] using s b i j h
    · simpa [internal,src,dst] using t e h
  · rintro ⟨n,h⟩
    refine ⟨n,fun b i hi => ?_,fun b i j hi => ?_,fun e he => ?_⟩
    · simpa [internal,src,dst] using h (.inl (b,i)) hi
    · simpa [internal,src,dst] using h (.inr (.inl (b,i,j))) hi
    · simpa [internal,src,dst] using h (.inr (.inr e)) he

theorem full_exit (T : Template k) (R : Region k) (hR : R.Nonempty) :
    ∃ e, ¬internal T e R := by
  by_contra! h
  have hc (b : Bool) (i : Fin k) : c b i ∉ R := by
    simpa [internal,src,dst] using h (.inl (b,i))
  obtain ⟨⟨b,i,_|j⟩,mem⟩ := hR
  · exact hc b i mem
  · have t : c b i ∈ R ↔ (b,i,some j) ∈ R := by
      simpa [internal,src,dst] using h (.inr (.inl (b,i,j)))
    exact hc b i (t.mpr mem)

/-- One extra pair of traversals on each member of D. -/
def Served (T : Template k) (a : Label k) (D : Finset (Link k)) :=
  ∀ R, Closed T a R → ∃ e ∈ D, ¬internal T e R

theorem internal_union (P : Finset (Region k)) (e : Link k)
    (h : ∀ R ∈ P, internal T e R) : internal T e (P.biUnion id) := by
  unfold internal at *
  cases hd : dst T e with
  | none =>
    simp only [hd,reduceCtorEq,exists_false,and_false,iff_false] at h
    simpa using (show src e ∉ P.biUnion id from fun u => by
      obtain ⟨R,hR,mem⟩ := mem_biUnion.mp u; exact h R hR mem)
  | some v =>
    simp only [hd,Option.some.injEq,exists_eq_right'] at h
    simp only [Option.some.injEq,exists_eq_right',mem_biUnion,id_eq]
    exact exists_congr fun R => and_congr_right fun hR => h R hR

theorem service_lower {D : Finset (Link k)} (hd : Served T a D) :
    components T a ≤ D.card := by
  classical
  apply Finset.sup_le
  intro P hp
  obtain ⟨all,dis⟩ := (mem_filter.mp hp).2
  suffices ∀ Q : Finset (Region k), Q ⊆ P →
      Q.card ≤ (D.filter fun e => ∃ R ∈ Q, ¬internal T e R).card from
    (this P (Subset.refl _)).trans (card_filter_le _ _)
  intro Q
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    intro sub
    rcases eq_empty_or_nonempty Q with h|⟨R,hR⟩
    · simp [h]
    have cl : Closed T a (Q.biUnion id) := by
      apply (closed_iff _ _ _).mpr
      refine ⟨?_,fun e he => internal_union _ _ fun U hu =>
        ((closed_iff _ _ _).mp (all _ (sub hu))).2 e he⟩
      obtain ⟨u,hu⟩ := (all _ (sub hR)).1
      exact ⟨u,mem_biUnion.mpr ⟨R,hR,hu⟩⟩
    obtain ⟨e,he,hout⟩ := hd _ cl
    have unique : ∃ U ∈ Q, ¬internal T e U ∧ ∀ W ∈ Q, W ≠ U → internal T e W := by
      unfold internal at *
      by_cases h : src e ∈ Q.biUnion id
      · have no : ¬∃ w ∈ Q.biUnion id, dst T e = some w := fun u => hout (iff_of_true h u)
        obtain ⟨U,hU,hu⟩ := mem_biUnion.mp h
        have z (W : Region k) (hw : W ∈ Q) : ¬∃ w ∈ W, dst T e = some w := by
          rintro ⟨w,hw',eq⟩;exact no ⟨w,mem_biUnion.mpr ⟨W,hw,hw'⟩,eq⟩
        exact ⟨U,hU,fun b => z U hU (b.mp hu),fun W hw ne => iff_of_false
          (fun m => disjoint_left.mp (dis (sub hw) (sub hU) ne) m hu) (z W hw)⟩
      · have yes : ∃ w ∈ Q.biUnion id, dst T e = some w := by
          by_contra no;exact hout (iff_of_false h no)
        obtain ⟨w,inUnion,eq⟩ := yes
        obtain ⟨U,hU,hu⟩ := mem_biUnion.mp inUnion
        have z (W : Region k) (hw : W ∈ Q) : src e ∉ W :=
          fun m => h (mem_biUnion.mpr ⟨W,hw,m⟩)
        refine ⟨U,hU,fun b => z _ hU (b.mpr ⟨w,hu,eq⟩), fun W hw ne =>
          iff_of_false (z _ hw) ?_⟩
        rintro ⟨y,hy,g⟩
        obtain rfl := Option.some.inj (g.symm.trans eq)
        exact disjoint_left.mp (dis (sub hw) (sub hU) ne) hy hu
    obtain ⟨U,hu,nc,un⟩ := unique
    have recu := ih (Q.erase U) (erase_ssubset hu) ((erase_subset _ _).trans sub)
    rw [card_erase_of_mem hu] at recu
    have smaller : (D.filter fun f => ∃ R ∈ Q.erase U, ¬internal T f R) ⊂
        (D.filter fun f => ∃ R ∈ Q, ¬internal T f R) := by
      apply (ssubset_iff_of_subset ?_).mpr
      · refine ⟨e,mem_filter.mpr ⟨he,U,hu,nc⟩,fun m => ?_⟩
        obtain ⟨W,hw,hc⟩ := (mem_filter.mp m).2
        exact hc (un W (mem_erase.mp hw).2 (mem_erase.mp hw).1)
      intro f hf
      obtain ⟨d,W,hw,n⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨d,W,(mem_erase.mp hw).2,n⟩
    have := card_lt_card smaller
    omega

open scoped Classical in
def lost (T : Template k) (a : Label k) (D : Finset (Link k)) :=
  (univ.filter fun R : Region k => Closed T a R ∧ ∀ e ∈ D, internal T e R).biUnion id

theorem lost_iff (v : V k) (D : Finset (Link k)) :
    v ∈ lost T a D ↔ ∃ R, (Closed T a R ∧ ∀ e ∈ D, internal T e R) ∧ v ∈ R := by
  classical
  simp [lost]

theorem lost_ok (D : Finset (Link k)) (e : Link k) (h : chosen T a e ∨ e ∈ D) :

    internal T e (lost T a D) := by
  classical
  apply internal_union
  intro R hr

  obtain ⟨hc,hm⟩ := (mem_filter.mp hr).2
  exact h.elim (((closed_iff _ _ _).mp hc).2 e) (hm e)

theorem lost_mono {D E : Finset (Link k)} (h : D ⊆ E) :
    lost T a E ⊆ lost T a D := by
  intro v hv
  obtain ⟨R,⟨hc,hm⟩,hr⟩ := (lost_iff _ _).mp hv
  exact (lost_iff _ _).mpr ⟨R,⟨hc,fun e he => hm _ (h he)⟩,hr⟩

theorem service_upper (T : Template k) (a : Label k) :
    ∃ D : Finset (Link k), Served T a D ∧ D.card ≤ components T a := by
  classical
  suffices ∀ j : ℕ, ∀ D : Finset (Link k), ∀ P : Finset (Region k),
      (lost T a D).card ≤ j → Packs T a P → D.card ≤ P.card →
      (∀ R ∈ P, Disjoint R (lost T a D)) →
      ∃ E : Finset (Link k), Served T a E ∧ E.card ≤ components T a by
    exact this _ ∅ ∅ le_rfl (by simp [Packs,Set.PairwiseDisjoint,Set.Pairwise])
      (by simp) (by simp)
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro D P hj hp hcard sep
    by_cases hd : Served T a D
    · exact ⟨D,hd,hcard.trans (le_sup (f := Finset.card)
        (show P ∈ packs T a from mem_filter.mpr ⟨mem_univ _,hp⟩))⟩
    have u : (lost T a D).Nonempty := by
      unfold Served at hd
      push Not at hd
      obtain ⟨R,hR,m⟩ := hd
      obtain ⟨v,hv⟩ := hR.1
      exact ⟨v,(lost_iff _ _).mpr ⟨R,⟨hR,m⟩,hv⟩⟩
    obtain ⟨e,he⟩ := full_exit T _ u
    let E := insert e D
    have lt : lost T a E ⊂ lost T a D := by
      refine ⟨lost_mono (subset_insert _ _),fun h => ?_⟩
      have eq := Subset.antisymm h (lost_mono (subset_insert e D) : lost T a E ⊆ lost T a D)
      exact he (eq.symm ▸ lost_ok (T:=T) (a:=a) E e (Or.inr (mem_insert_self _ _)))
    let W := lost T a D \ lost T a E
    have wn : W.Nonempty := sdiff_nonempty.mpr lt.2
    have wc : Closed T a W := by
      apply (closed_iff _ _ _).mpr
      refine ⟨wn,fun f hf => ?_⟩
      have x := lost_ok (T:=T) (a:=a) D f (.inl hf)
      have y := lost_ok (T:=T) (a:=a) E f (.inl hf)
      unfold internal at *
      cases h : dst T f <;> simp [h,W] at x y ⊢ <;> simp [x,y]
    have d (R : Region k) (hr : R ∈ P) : Disjoint R W :=
      (sep R hr).mono_right sdiff_subset
    have nw : W ∉ P := fun m => wn.ne_empty (disjoint_self.mp (d _ m))
    refine ih _ ((card_lt_card lt).trans_le hj) E (insert W P) le_rfl ?_ ?_ ?_
    · refine ⟨fun R hr => (mem_insert.mp hr).elim (fun eq => eq.symm ▸ wc) (hp.1 R),?_⟩
      intro R hr S hs ne
      rcases mem_insert.mp hr with rfl|hr <;> rcases mem_insert.mp hs with rfl|hs
      · exact False.elim (ne rfl)
      · exact (d S hs).symm
      · exact d R hr
      · exact hp.2 hr hs ne
    · rw [card_insert_of_notMem nw]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ hcard)
    · intro R hr
      rcases mem_insert.mp hr with rfl|hr
      · exact sdiff_disjoint
      · exact (sep _ hr).mono_right lt.1

end Star
