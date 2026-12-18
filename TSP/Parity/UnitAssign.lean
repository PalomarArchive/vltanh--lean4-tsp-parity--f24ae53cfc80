module
public import TSP.Parity.PackedGraph
public import TSP.Parity.UnitPieces

@[expose] public section
noncomputable section
namespace Fixture.Wiring
open Finset Journey UnitNet
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
variable {V E P L : Type} {n m k r u b : ℕ} {G : Board.Shape V E P}
  {T : Board.Signed G k} {F : Star.Formula m n k}
  (w : Wiring T F L) {R : Row r u} (Y : Cover R) (a : Fin n → Bool)

def pass (t : Star.Triple) : ℕ := if Star.bad t = 0 then 1 else 0

def assign (T : Board.Signed G k) (F : Star.Formula m n k) (Y : Cover R) (a : Fin n → Bool) :
    Road n m 9 u 0 V E P L → ℕ
  | .inl (x,i) => (T.sign i == a x).toNat
  | .inr (.inl i) => pass (bits F a i)
  | .inr (.inr (.inl (x,_,j))) => through (a x) j
  | .inr (.inr (.inr (.inl (i,j)))) =>
      if Star.bad (bits F a i) = 0 then Y.use (bits F a i) j else 0
  | .inr (.inr (.inr (.inr (_,j)))) => Fin.elim0 j

theorem literal_bit (i : Fin m) :
    rp T F (assign (L:=L) T F Y a) i = taps (bits F a i) (pass (bits F a i)) := by
  funext j
  cases j with
  | none => rfl
  | some j =>
    simp only [rp,slot,assign,taps,T.polarity,bits,Star.lit]
    cases (F (i,j)).2.1 <;> cases a (F (i,j)).1 <;> rfl

theorem cap_taps (i : Fin r) (t : Star.Triple) (bad : Star.bad t ≠ 0) :
    R.degree (fun _ => 0) (taps t 0) i ≤ 2 := by
  have low (t : Star.Triple) : Star.bad t ≠ 0 → Star.count3 t ≤ 2 := by revert t;decide +kernel
  apply le_trans (single_le_sum (f:= R.degree (fun _ => 0) (taps t 0)) (fun _ _ => Nat.zero_le _) (mem_univ i))
  rw [R.cost,Fintype.sum_option]
  simpa [Fin.sum_univ_three,taps,Star.count3] using low t bad

theorem unit_degrees [Fintype V] [Fintype E] [Fintype P] [Fintype L] [DecidableEq V] [DecidableEq L]
    (x : City n m 8 r 1 V L) : deg (w.graph checker R middle) (assign T F Y a) x ≤ 2 := by
  rw [w.degree]
  rcases x with ⟨x,v,j⟩|⟨i,j⟩|⟨l,j⟩
  · have eq : w.cp (assign T F Y a) x v = choose (a x) := by
      funext b
      simp [cp,rail,assign,w.pin.polarity,choose]
    rw [incidence,eq]
    exact (check_degrees (a x) j).le
  · rw [incidence,literal_bit]
    simp only [rowLink,assign,pass]
    by_cases t : Star.bad (bits F a i) = 0
    · simp only [t,↓reduceIte]
      exact (Y.exactDeg _ t j).le
    simp only [t,↓reduceIte]
    exact cap_taps _ _ t
  rw [incidence,mid]
  simp only [sp,endLink,assign,pass]
  split_ifs <;> decide

def marks [DecidableEq V] [DecidableEq L] (_R : Row r u) (a : Fin n → Bool) :
    Finset (City n m 8 r 1 V L) :=
  (errors F a ×ˢ (univ : Finset (Option (Fin r)))).image fun p =>
    p.2.elim (stem (w.dup.symm p.1).1 0) (fun j => row p.1 j)

theorem equal_bits (h : Routing.RowsEqual w.mates F) (l : L) (b : Bool) :
    bits F a (w.dup (l,!b)) = bits F a (w.dup (l,b)) := by
  funext i
  have u := h (w.dup (l,b)) i
  simp only [mates,Equiv.symm_apply_apply] at u
  simp only [bits,Star.lit,(Prod.mk.inj u).1,(Prod.mk.inj u).2]

theorem pattern [DecidableEq V] [DecidableEq L]
    (z : City n m 8 r 1 V L → Bool)
    (st : Stable (w.graph checker R middle) (assign T F Y a) z)
    (clean : ∀ v ∈ w.marks R a, z v = false) : w.Pattern checker R a z := by
  have avoid (i : Fin m) (u : Star.bad (bits F a i) ≠ 0) (p : Option (Fin r)) :
      z (p.elim (stem (w.dup.symm i).1 0) (fun j => row i j)) = false :=
    clean _ (mem_image.mpr ⟨(i,p),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,u⟩,mem_univ _⟩,rfl⟩)
  refine ⟨?_,?_,?_⟩
  · intro x v j
    exact check_joined (a x) (fun t => z (check x v t))
      (fun e => st (checkLink x v e)) j (checker.port (true,true))
  · intro l b j
    have eq : j = 0 := Subsingleton.elim _ _
    subst j
    by_cases y : Star.bad (bits F a (w.dup (l,b))) = 0
    · have d := st (endLink (w.dup (l,b))) (by simp [assign,endLink,pass,y])
      simpa [graph,link,endLink,middle] using d
    have q := avoid _ y none
    simp only [Option.elim_none,Equiv.symm_apply_apply] at q
    exact (avoid _ y (some (R.port none))).trans q.symm
  intro i
  by_cases y : Star.bad (bits F a i) = 0
  · apply ends_ok (g:=Y.use (bits F a i)) (fun v => (Y.exactDeg _ y v).symm ▸ even_two)
      (Y.exits _ y)
    intro j e
    exact st (rowLink i j) (by simpa [rowLink,assign,y] using e)
  exact ends_zero _ _ (fun j => avoid _ y (some j))

include Y in
theorem offer [Fintype V] [Fintype E] [Fintype P] [Fintype L] [DecidableEq V] [DecidableEq L]
    [DecidableEq E] [DecidableEq P]
    (limit : Routing.Limited w.mates T F b) (root : City n m 8 r 1 V L) :
    ∃ l, Tour root l ∧ fare (two (w.graph checker R middle)) root l root ≤
      Fintype.card (City n m 8 r 1 V L) + (b + Star.violations F a * (r+1)) + 2 := by
  have pack := limited limit (f:=assign T F Y a) (a:=a)
    (fun x i t => by simp [rail,assign,t]) (w.marks R a) (w.pattern Y a)
  obtain ⟨l,t,le⟩ := upper (fun _ => rfl) (w.unit_degrees Y a) pack root
  have size : (w.marks R a).card ≤ Star.violations F a * (r+1) := by
    unfold marks
    apply card_image_le.trans
    simp [count_errors]
  exact ⟨l,t,le.trans (by omega)⟩
end Fixture.Wiring
