module
public import TSP.Parity.Subdivision

@[expose] public section
noncomputable section
namespace Journey
open Finset Star
set_option maxHeartbeats 2000000
variable {X R B : Type} {l : ℕ}
variable {M : Mesh X R B} {r : R → ℕ} {p : B → Chain (l+1)}

def Joined (M : Mesh X R B) (r : R → ℕ) (p : B → Chain (l+1)) :=
  ∀ z : X → Bool,
    (∀ e, 0 < r e → z (M.rail.a e) = z (M.rail.b e)) →
    (∀ b, Whole (p b) → z (M.path.a b) = z (M.path.b b)) →
    ∀ x y, z x = z y

theorem follow (u v : X) (b : B) (z : Site X B l → Bool) (p : Chain (l+1))
    (h : ∀ i, 0 < p.mult i → z (before u b i) = z (after v b i)) :
    (Whole p → z (.inl u) = z (.inl v)) ∧
    (∀ j : Fin l, z (.inr (b,j)) = z (.inl u) ∨ z (.inr (b,j)) = z (.inl v)) := by
  have f (i : Fin (l+1)) (hi : ∀ a < i, 0 < p.mult a) :
      z (before u b i) = z (.inl u) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have step : j.succ.val = j.castSucc.val + 1 := rfl
      have t := (h j.castSucc (hi _ (by omega))).symm.trans (ih (fun a ha => hi a (by omega)))
      simpa [after,before] using t
  have g (i : Fin (l+1)) (hi : ∀ a > i, 0 < p.mult a) :
      z (after v b i) = z (.inl v) := by
    induction i using Fin.reverseInduction with
    | last => simp [after]
    | cast j ih =>
      have step : j.succ.val = j.castSucc.val + 1 := rfl
      have t := (h j.succ (hi _ (by omega))).trans (ih (fun a ha => hi a (by omega)))
      simpa [before,after] using t
  constructor
  · intro full
    exact (f (Fin.last _) (fun a _ => full a)).symm.trans
      ((h _ (full _)).trans (g _ (fun a _ => full a)))
  intro j
  by_cases q : ∀ a < j.succ, 0 < p.mult a
  · left; simpa [before] using f _ q
  push Not at q
  obtain ⟨a,ha,h0⟩ := q
  have t : ∀ i > j.castSucc, 0 < p.mult i := by
    intro i hi
    by_contra! e
    have := p.gap i a (by omega) (by omega)
    have step : j.succ.val = j.castSucc.val + 1 := rfl
    omega
  right; simpa [after] using g _ t

variable [Fintype R] [Fintype B]

theorem extract_join (h : Euler (subdivide M l) (counts r (fun b => (p b).mult))) :
    Joined M r p := by
  classical
  intro z big small
  let col (b : B) (n : ℕ) :=
    if ∀ i : Fin (l+1), i.val < n → 0 < (p b).mult i then z (M.path.a b) else z (M.path.b b)
  let paint : Site X B l → Bool := Sum.elim z fun q => col q.1 (q.2.val+1)
  have ok (e : Segment R B l) (he : 0 < counts r (fun b => (p b).mult) e) :
      paint ((subdivide M l).a e) = paint ((subdivide M l).b e) := by
    rcases e with e|⟨b,i⟩
    · exact big e he
    change 0 < (p b).mult i at he
    change paint (before (M.path.a b) b i) = paint (after (M.path.b b) b i)
    have endc : paint (.inl (M.path.b b)) = col b (l+1) := by
      unfold col;split
      · rename_i hc;exact (small b (fun j => hc _ j.isLt)).symm
      rfl
    rw [before_color _ _ _ paint (col b) (by simp [col,paint]) (fun _ => rfl),
      after_color _ _ _ paint (col b) endc (fun _ => rfl)]
    have eq : (∀ a : Fin (l+1), a.val < i.val+1 → 0 < (p b).mult a) ↔
        ∀ a : Fin (l+1), a.val < i.val → 0 < (p b).mult a := by
      refine ⟨fun t a ha => t a (by omega),fun t a ha => ?_⟩
      by_cases e : a = i
      · exact e.symm ▸ he
      exact t a (by omega)
    simp only [col,eq]
  exact fun x y => h.2 paint ok (.inl x) (.inl y)

def EvenBase (M : Mesh X R B) (r : R → ℕ) (p : B → Chain (l+1)) :=
  ∀ z, (ends M.rail (fun e => r e % 2) z + ends M.path (fun b => (p b).bit) z) % 2 = 0

theorem mesh_iff :
    Euler (subdivide M l) (counts r (fun b => (p b).mult)) ↔ EvenBase M r p ∧ Joined M r p := by
  have tariff (z : Site X B l → ℕ) : ends (subdivide M l) (counts r (fun b => (p b).mult)) z % 2 =
      (ends M.rail (fun e => r e % 2) (z ∘ Sum.inl) +
      ends M.path (fun b => (p b).bit) (z ∘ Sum.inl)) % 2 := by
    rw [base_parity M r _ (fun b i => ((p b).same i).trans ((p b).same 0).symm)]
    simp only [Chain.same]
  constructor
  · intro h
    refine ⟨fun z => ?_,extract_join h⟩
    exact (tariff (Sum.elim z (fun _ => 0))).symm.trans (h.1 _)
  rintro ⟨even,joined⟩
  refine ⟨fun z => (tariff z).trans (even _),?_⟩
  intro z h
  have travel (b : B) := follow (M.path.a b) (M.path.b b) b z (p b)
    (fun i hi => h (.inr (b,i)) hi)
  have base := joined (z ∘ Sum.inl) (fun e he => h (.inl e) he) (fun b => (travel b).1)
  have each (v : Site X B l) : ∃ x, z v = z (.inl x) := by
    rcases v with x|⟨b,j⟩
    · exact ⟨_,rfl⟩
    rcases (travel b).2 j with e|e <;> exact ⟨_,e⟩
  intro u v
  obtain ⟨x,hx⟩ := each u
  obtain ⟨y,hy⟩ := each v
  exact hx.trans ((base x y).trans hy.symm)
end Journey
