module
public import TSP.Parity.Cyclic
public import TSP.Parity.GraphicAssign

@[expose] public section
noncomputable section
namespace Fixture
open Finset
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2400
variable {V E P L : Type} {n m k c r e u : ℕ} {G : Board.Shape V E P}
  {T : Board.Signed G k} {F : Star.Formula m n k}
  {C : Check c e} {R : Row r u} [Fintype V] [Fintype E] [Fintype P]

theorem variable_joined (tally : Board.Tally G) (s : Board.Sockets T)
    (good : Board.Good G) (ex : Board.Exits G)
    (z : V → Bool) (h : ∀ i, z (G.left i) = z (G.right i)) :
    ∃ b, ∀ v, z v = b := by
  classical
  let a : E ⊕ P → Bool
    | .inl i => z (G.left i)
    | .inr p => z (G.port p)
  have one (p : Board.Pin E P) : a (Board.line p) = z (Board.owner G p) := by
    rcases p with ⟨i,b⟩|p
    · cases b
      · exact h _
      rfl
    rfl
  have load (v) : G.load (fun i => (a i).toNat) v = 4*(z v).toNat := by
    rw [s.load tally]
    simp [Board.Sockets.wire,one,← s.vertex]
    omega
  have ev : Board.Even G a := fun v => by rw [load];omega
  have free : Board.mixed G a = 0 := by
    unfold Board.mixed
    apply sum_eq_zero
    intro v _
    rw [load]
    split <;> omega
  have t := good a ev
  dsimp only at t
  rw [free] at t
  have all : ∃ b, ∀ p, z (G.port p) = b := by
    have tot (v : Bool) : v.toNat + (!v).toNat = 1 := by cases v <;> rfl
    have y := sum_congr (s₁:=univ) rfl (fun p _ => tot (a (.inr p)))
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at y
    rcases min_le_iff.mp t with t|t
    · refine ⟨false,fun p => ?_⟩
      have b := (sum_eq_zero_iff_of_nonneg (f:=fun p => (a (.inr p)).toNat) (s:=univ)
        (fun _ _ => Nat.zero_le _)).mp (by omega) p (mem_univ _)
      simpa [a] using b
    refine ⟨true,fun p => ?_⟩
    have b := (sum_eq_zero_iff_of_nonneg (f:=fun p => (!(a (.inr p))).toNat) (s:=univ)
      (fun _ _ => Nat.zero_le _)).mp (by omega) p (mem_univ _)
    simpa [a] using b
  obtain ⟨b,w⟩ := all
  refine ⟨b,fun v => ?_⟩
  by_contra f
  obtain ⟨i|p,t⟩ := ex (univ.filter (fun x => z x ≠ b)) ⟨v,mem_filter.mpr ⟨mem_univ _,f⟩⟩
  · exact t (by simp [Board.internal,h])
  exact t (by simp [Board.internal,w])

theorem street_join : street.Joined (fun _ => 1) := by unfold Box.Joined Box.Fixed;decide +kernel

theorem graph_joined (w : Wiring T F L) (tally : Board.Tally G)
    (good : Board.Good G) (ex : Board.Exits G) (link : Linked F)
    (hc : C.Joined (fun _ => 1)) (hr : R.Joined (fun _ => 1)) :
    Joined (w.graph C R street) (fun _ => 1) := by
  intro z h
  let y (x : Fin n) (v : V) := z (check x v (C.port (true,true)))
  have cv (x v i) : z (check x v i) = y x v :=
    hc (fun j => z (check x v j)) (fun j _ => h (checkLink x v j) (Nat.zero_lt_succ _)) i _
  have endpt (x) (p : Board.Pin E P) : z (w.contact C x p) = y x (Board.owner G p) := by
    rw [Wiring.contact,cv,w.pin.vertex]
  have a (x) (i) : y x (G.left i) = y x (G.right i) := by
    have t := h (rail x (.inl i)) (Nat.zero_lt_succ _)
    simpa only [Wiring.graph,rail,Wiring.link,endpt,Board.owner,Bool.false_eq_true,↓reduceIte] using t
  choose bit e using fun x => variable_joined tally w.pin good ex (y x) (a x)
  have rv (i j l) : z (row i j) = z (row i l) :=
    hr (fun j => z (row i j)) (fun j _ => h (rowLink i j) (Nat.zero_lt_succ _)) _ _
  have lit (i j t) : z (row i t) = bit (F (i,j)).1 := by
    have g := h (rail (F (i,j)).1 (.inr (T.slots (F (i,j)).2))) (Nat.zero_lt_succ _)
    simp only [Wiring.graph,rail,Wiring.link,Wiring.literal,Prod.mk.eta,
      Equiv.symm_apply_apply,endpt,e] at g
    exact (rv _ _ _).trans g.symm
  have fixed := link bit (fun i j r => (lit i j (R.port none)).symm.trans (lit i r _))
  have touch (v) : ∃ x, z v = bit x := by
    rcases v with ⟨x,v,j⟩|⟨i,j⟩|⟨l,j⟩
    · exact ⟨x,(cv x v j).trans (e _ _)⟩
    · exact ⟨_,lit i 0 j⟩
    have g := h (endLink (w.dup (l,true))) (Nat.zero_lt_succ _)
    simp only [Wiring.graph,endLink,Wiring.link,Equiv.symm_apply_apply] at g
    have t := street_join (fun j => z (stem l j))
      (fun i _ => h (stemLink l i) (Nat.zero_lt_succ _)) j (street.port true)
    exact ⟨_,t.trans (g.symm.trans (lit _ 0 _))⟩
  intro v u
  obtain ⟨i,p⟩ := touch v
  obtain ⟨j,q⟩ := touch u
  exact p.trans ((fixed i j).trans q.symm)
end Fixture
