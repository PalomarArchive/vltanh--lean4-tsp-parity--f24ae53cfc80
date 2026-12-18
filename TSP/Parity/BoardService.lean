module
public import TSP.Parity.Board

@[expose] public section
noncomputable section
namespace Board
open Finset
variable {V E P : Type} {G : Shape V E P}
  {s : E ⊕ P → Bool} {B bound : ℕ}

def Exits (G : Shape V E P) :=
  ∀ R : Finset V, R.Nonempty → ∃ e, ¬ internal G e R

section
variable [Fintype V]
open scoped Classical in
def lost (G : Shape V E P) (s : E ⊕ P → Bool) (D : Finset (E ⊕ P)) :=
  (univ.filter fun R : Finset V => Closed G s R ∧ ∀ e ∈ D, internal G e R).biUnion id

theorem lost_iff (v : V) (D : Finset (E ⊕ P)) :
    v ∈ lost G s D ↔ ∃ R, (Closed G s R ∧ ∀ e ∈ D, internal G e R) ∧ v ∈ R := by
  classical
  simp [lost]

theorem lost_ok (D : Finset (E ⊕ P)) (e : E ⊕ P) (h : s e = true ∨ e ∈ D) :
    internal G e (lost G s D) := by
  classical
  have a (R : Finset V) (u : Closed G s R ∧ ∀ e ∈ D, internal G e R) :
      internal G e R := h.elim (u.1.2 e) (u.2 e)
  cases e with
  | inl i =>
    simp only [internal,lost_iff]
    exact exists_congr fun R => and_congr_right fun u => a R u
  | inr p =>
    intro u
    obtain ⟨R,hr,m⟩ := (lost_iff _ _).mp u
    exact (a R hr) m

theorem lost_mono {D H : Finset (E ⊕ P)} (h : D ⊆ H) :
    lost G s H ⊆ lost G s D := by
  intro v hv
  obtain ⟨R,⟨hc,hm⟩,hr⟩ := (lost_iff _ _).mp hv
  exact (lost_iff _ _).mpr ⟨R,⟨hc,fun e he => hm _ (h he)⟩,hr⟩

/-- Each new doubled rail releases a nonempty closed region.
The released regions are disjoint. -/
theorem service (h : Exits G) (thin : Sparse G s B bound) :
    ∃ D : Finset (E ⊕ P), Served G s D ∧ B * D.card ≤ bound := by
  classical
  suffices ∀ j : ℕ, ∀ D : Finset (E ⊕ P), ∀ Q : Finset (Finset V),
      (lost G s D).card ≤ j → (∀ R ∈ Q, Closed G s R) →
      (Q : Set (Finset V)).PairwiseDisjoint id → D.card ≤ Q.card →
      (∀ R ∈ Q, Disjoint R (lost G s D)) →
      ∃ H : Finset (E ⊕ P), Served G s H ∧ B * H.card ≤ bound by
    exact this _ ∅ ∅ le_rfl (by simp) (by simp [Set.PairwiseDisjoint,Set.Pairwise])
      (by simp) (by simp)
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro D Q hj hc hp hcard sep
    by_cases hd : Served G s D
    · exact ⟨D,hd,(Nat.mul_le_mul_left B hcard).trans (thin Q hc hp)⟩
    have u : (lost G s D).Nonempty := by
      unfold Served at hd
      push Not at hd
      obtain ⟨R,hR,m⟩ := hd
      obtain ⟨v,hv⟩ := hR.1
      exact ⟨v,(lost_iff _ _).mpr ⟨R,⟨hR,m⟩,hv⟩⟩
    obtain ⟨e,he⟩ := h _ u
    let H := insert e D
    have lt : lost G s H ⊂ lost G s D := by
      refine ⟨lost_mono (subset_insert _ _),fun h => ?_⟩
      have eq := Subset.antisymm h (lost_mono (subset_insert e D) : lost G s H ⊆ lost G s D)
      exact he (eq.symm ▸ lost_ok (G:=G) (s:=s) H e (Or.inr (mem_insert_self _ _)))
    let W := lost G s D \ lost G s H
    have wn : W.Nonempty := sdiff_nonempty.mpr lt.2
    have wc : Closed G s W := by
      refine ⟨wn,fun f hf => ?_⟩
      have x := lost_ok (G:=G) (s:=s) D f (.inl hf)
      have y := lost_ok (G:=G) (s:=s) H f (.inl hf)
      cases f <;> simp only [internal,W,mem_sdiff] at x y ⊢ <;> simp [x,y]
    have d (R : Finset V) (hr : R ∈ Q) : Disjoint R W :=
      (sep R hr).mono_right sdiff_subset
    have nw : W ∉ Q := fun m => wn.ne_empty (disjoint_self.mp (d _ m))
    refine ih _ ((card_lt_card lt).trans_le hj) H (insert W Q) le_rfl ?_ ?_ ?_ ?_
    · exact fun R hr => (mem_insert.mp hr).elim (fun eq => eq.symm ▸ wc) (hc R)
    · intro R hr S hs ne
      rcases mem_insert.mp hr with rfl|hr <;> rcases mem_insert.mp hs with rfl|hs
      · exact False.elim (ne rfl)
      · exact (d S hs).symm
      · exact d R hr
      · exact hp hr hs ne
    · rw [card_insert_of_notMem nw]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ hcard)
    · intro R hr
      rcases mem_insert.mp hr with rfl|hr
      · exact sdiff_disjoint
      · exact (sep _ hr).mono_right lt.1

end

def meets (G : Shape V E P) (e : E ⊕ P) (R : Finset V) :=
  match e with
  | .inl i => G.left i ∈ R ∨ G.right i ∈ R
  | .inr p => G.port p ∈ R

theorem exits_once {e : E ⊕ P} {R : Finset V} (h : ¬ internal G e R) :
    meets G e R ∧ ∃ v ∈ R, ∀ S : Finset V, S ⊆ R → v ∉ S → ¬meets G e S := by
  cases e with
  | inl i =>
    simp only [internal,meets] at h ⊢
    by_cases l : G.left i ∈ R
    · have r : G.right i ∉ R := fun u => h (iff_of_true l u)
      exact ⟨.inl l,_,l,fun _ hs a => fun m => m.elim a (fun b => r (hs b))⟩
    have r : G.right i ∈ R := by by_contra n; exact h (iff_of_false l n)
    exact ⟨.inr r,_,r,fun _ hs a => fun m => m.elim (fun b => l (hs b)) a⟩
  | inr p =>
    have u : G.port p ∈ R := not_not.mp h
    exact ⟨u,_,u,fun _ _ a => a⟩

/-- Every set of vertices without odd rails needs at least its own
cardinality in distinct doubled rails incident to it. -/
theorem isolated_bound {D : Finset (E ⊕ P)} (hd : Served G s D)
    (U : Finset V) (hu : ∀ R ⊆ U, R.Nonempty → Closed G s R) : U.card ≤ D.card := by
  classical
  suffices ∀ R ⊆ U, R.card ≤ (D.filter fun e => meets G e R).card from
    (this U (Subset.refl _)).trans (card_filter_le _ _)
  intro R
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro sub
    rcases eq_empty_or_nonempty R with h|h
    · simp [h]
    obtain ⟨e,he,ex⟩ := hd R (hu R sub h)
    obtain ⟨m,v,hv,no⟩ := exits_once ex
    have ih' := ih (R.erase v) (erase_ssubset hv) ((erase_subset _ _).trans sub)
    rw [card_erase_of_mem hv] at ih'
    have lt : (D.filter fun f => meets G f (R.erase v)) ⊂ (D.filter fun f => meets G f R) := by
      apply (ssubset_iff_of_subset ?_).mpr
      · exact ⟨e,mem_filter.mpr ⟨he,m⟩,fun a =>
          no _ (erase_subset _ _) (notMem_erase _ _) (mem_filter.mp a).2⟩
      intro f hf
      obtain ⟨hf,w⟩ := mem_filter.mp hf
      refine mem_filter.mpr ⟨hf,?_⟩
      revert w
      cases f
      · exact Or.imp (fun t => (mem_erase.mp t).2) (fun t => (mem_erase.mp t).2)
      · exact fun t => (mem_erase.mp t).2
    have := card_lt_card lt
    omega
end Board
