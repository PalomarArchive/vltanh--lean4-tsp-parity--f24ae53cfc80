module
public import TSP.Parity.Cost
public import TSP.Parity.Connect

@[expose] public section
noncomputable section
namespace Star
open Finset
set_option maxHeartbeats 2500000
variable {L k m n : ℕ}

theorem spanning_served {T : Template k} {F : Formula m n k} {w : Flow n m k L}
    (h : Spanning T F w) (x : Fin n) : Served T (w.bits x) (doubles w x) := by
  intro R cl
  by_contra! hh
  let z : Cut n m k := ⟨fun y v _ => decide (y = x ∧ v ∈ R),fun _ => false,fun _ => false⟩
  have hc : NoCrossing T F w z := by
    refine ⟨fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro y e he
    by_cases b : y = x
    · subst y
      have u := he.elim (((closed_iff _ _ _).mp cl).2 e) (fun p => hh e (mem_filter.mpr ⟨mem_univ _,p⟩))
      rcases e with q|⟨d,i,j⟩|e
      · rcases q with ⟨d,i⟩;simp [internal,src,dst] at u; simp [across,z,src,u]
      · simp [internal,src,dst] at u; simp [across,z,src,u]
      · simp [internal,src,dst] at u; simp [across,z,src,u]
    · rcases e with q|⟨d,i,j⟩|e <;> simp [across,z,b]
  obtain ⟨v,hv⟩ := cl.1
  have := (h z hc).1 x v true
  simp [z,hv] at this

theorem spanning_of_served {T : Template k} {F : Formula m n k} {w : Flow n m k L}
    (h : ∀ x, Served T (w.bits x) (doubles w x))
    (c : ∀ x v b, Whole (w.check x v b))
    (a : ∀ p, Whole (w.arm p)) (s : ∀ i, Whole (w.stem i)) : Spanning T F w := by
  rintro z ⟨hc,ha,hs,he⟩
  have zz (i : Fin m) := hs i (s i)
  have zl (p : Fin m × I) : z.literal p = false := (ha p (a p)).trans (zz _)
  have zn (x : Fin n) (v : V k) (b : Bool) : z.node x v b = z.node x v false := by
    cases b
    · rfl
    exact hc x v false (c x v false)
  refine ⟨?_,zl,zz⟩
  intro x v b
  let R := univ.filter (fun y : V k => z.node x y false = true)
  have u (e : Link k) (m : chosen T (w.bits x) e ∨ 0 < w.extra x e) : internal T e R := by
    have p := he x e m
    rcases e with ⟨d,i⟩|⟨d,i,j⟩|e
    · rw [zn] at p
      simp only [src,across,zl] at p
      simp [R,internal,src,dst,p]
    · simp only [src,across] at p
      rw [zn x _ (polarityAt _ _),zn x _ ((T.signs d).spoke i j)] at p
      simp [R,internal,src,dst,p]
    · simp only [src,across] at p
      rw [zn x _ (polarityAt _ _),zn x _ (readBit _ _)] at p
      simp [R,internal,src,dst,p]
  rw [zn]
  by_contra! ne
  have nv : R.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,by simpa using ne⟩⟩
  obtain ⟨e,mem,out⟩ := h x R ((closed_iff _ _ _).mpr ⟨nv,fun e hi => u _ (.inl hi)⟩)
  exact out (u _ (.inr (mem_filter.mp mem).2))

end Star
