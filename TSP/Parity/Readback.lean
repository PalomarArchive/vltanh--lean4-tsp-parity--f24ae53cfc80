module
public import TSP.Parity.Degree

@[expose] public section
noncomputable section
namespace Star
open Journey Finset
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 2048
variable {k n m l : ℕ}

def recover (s : Bool) (n : ℕ) := if n%2 = 1 then s else !s

def readRails (T : Template k) (u : Link k → ℕ) : Label k := fun b =>
  ⟨fun i => recover ((T.signs b).port i) (u (.inl (b,i))),
   fun i j => recover ((T.signs b).spoke i j) (u (.inr (.inl (b,i,j)))),
   fun i j r => recover ((T.signs b).stub i j r)
      (u (.inr (.inr (if b then (i,j,r) else T.π.symm (i,j,r)))))⟩

theorem read_common (T : Template k) (u : Link k → ℕ) : Coherent T.π (readRails T u) := by
  intro e
  change recover (readBit (T.signs true).stub e) (u (.inr (.inr e))) =
    recover (readBit (T.signs false).stub (T.π e)) (u (.inr (.inr (T.π.symm (T.π e)))))
  rw [T.common e,Equiv.symm_apply_apply]

theorem read_single (T : Template k) (u : Link k → ℕ) (e : Link k) :
    single T (readRails T u) e = u e % 2 := by
  have t (s : Bool) (i : ℕ) : (mark s (recover s i)).toNat = i % 2 := by
    unfold recover
    split <;> cases s <;> simp [mark] <;> omega
  rcases e with ⟨b,i⟩|⟨b,i,j⟩|⟨i,j,r⟩
  · exact t _ _
  · exact t _ _
  · exact t _ _

theorem from_euler {T : Template k} {F : Formula m n k} (f : Road n m k l → ℕ)
    (h : Euler (graph T F l) f) :
    ∃ w : Flow n m k (l+1), EvenFlow T F w ∧ Spanning T F w ∧
      networkCost T F w = spend (graph T F l) f := by
  let r (e : Rails n k) := f (.inl e)
  let c (b : Bundle n m k) (i : Fin (l+1)) := f (.inr (b,i))
  have eq : counts r c = f := by funext e; cases e <;> rfl
  have good : Euler (subdivide (frame T F l) l) (counts r c) := eq.symm ▸ h
  let p := canon good
  let u (x : Fin n) (e : Link k) := r (x,e)
  let w : Flow n m k (l+1) :=
    ⟨fun x => readRails T (u x),fun x e => u x e / 2,fun x v b => p (.inl (x,v,b)),
      fun q => p (.inr (.inl q)),fun i => p (.inr (.inr i))⟩
  have vf : vector T w = f := by
    funext e
    rcases e with ⟨x,e⟩|⟨⟨x,v,b⟩|q|j,i⟩
    · change single T (readRails T (u x)) e + 2*(u x e/2) = u x e
      rw [read_single,Nat.mod_add_div]
    · rfl
    · rfl
    · rfl
  have hw : Euler (graph T F l) (vector T w) := vf.symm ▸ h
  obtain ⟨he,hs⟩ := (euler_iff T F w (fun x => read_common T (u x))).mp hw
  refine ⟨w,he,hs,?_⟩
  rw [cost_identity he,← edge_spend T F,vf]

theorem to_eulerian {T : Template k} {F : Formula m n k} {w : Flow n m k (l+1)}
    (he : EvenFlow T F w) (hs : Spanning T F w) :
    Euler (graph T F l) (vector T w) ∧
    spend (graph T F l) (vector T w) = networkCost T F w :=
  ⟨(euler_iff T F w he.1).mpr ⟨he,hs⟩,(edge_spend _ _ _).trans (cost_identity he).symm⟩

theorem closure (T : Template k) (F : Formula m n k) (l : ℕ) :
    ∃ d, Shortest (graph T F l) d ∧ Metric d ∧
      (∀ c, (∃ w : Flow n m k (l+1), EvenFlow T F w ∧ Spanning T F w ∧
          networkCost T F w ≤ c) ↔
        ∃ order, Tour (hubCity n m k l) order ∧
          fare d (hubCity n m k l) order (hubCity n m k l) ≤ c) := by
  obtain ⟨w,h,j,_⟩ := expand (l+1) T F (fun _ => paintAll false) (fun _ => (pure T _).1)
  obtain ⟨d,sh,met⟩ := metric_exists (hubCity n m k l) (to_eulerian h j).1
  refine ⟨d,sh,met,fun c => ⟨?_,?_⟩⟩
  · rintro ⟨u,he,hs,hc⟩
    obtain ⟨eu,price⟩ := to_eulerian he hs
    obtain ⟨order,visit,b⟩ := to_tour sh (hubCity n m k l) eu
    exact ⟨order,visit,(b.trans_eq price).trans hc⟩
  rintro ⟨order,visit,b⟩
  obtain ⟨f,hf,eq⟩ := to_euler sh visit
  obtain ⟨u,hu,su,cost⟩ := from_euler f hf
  exact ⟨u,hu,su,(cost.trans eq).trans_le b⟩

end Star
