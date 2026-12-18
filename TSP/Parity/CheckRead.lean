module
public import TSP.Parity.AssemblyDegree
public import TSP.Parity.UnitSimple

@[expose] public section
noncomputable section
namespace Fixture.Wiring
open Finset Journey UnitNet
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2048
variable {V E P L : Type} {n m k c r s e u h : ℕ} {G : Board.Shape V E P}
  {T : Board.Signed G k} {F : Star.Formula m n k}
  {w : Wiring T F L} {C : Check c e} {R : Row r u} {S : Stem s h}
  {f : Road n m e u h V E P L → ℕ} {d : City n m c r s V L → ℕ}

variable [DecidableEq V]
def color (x : Fin n) (v : V) (z : Fin c → Bool) : City n m c r s V L → Bool
  | .inl (y,t,j) => if x = y ∧ v = t then z j else false
  | .inr _ => false

theorem confined (x : Fin n) (v : V) (z : Fin c → Bool)
    (stable : C.Fixed (fun i => f (checkLink x v i)) z)
    (ports : ∀ b, 0 < w.cp f x v b → z (C.port b) = false)
    (zero : ∀ j, d (check x v j) = 0) :
    Fixed (w.graph C R S) f d (color x v z) := by
  have a (y : Fin n) (p : Board.Pin E P) (u : 0 < f (rail y (Board.line p))) :
      color (r:=r) (s:=s) x v z (w.contact C y p) = false := by
    simp only [contact,check,color]
    split
    · rename_i eq
      apply ports
      rw [cp,Board.Sockets.wire,eq.1,eq.2,Prod.mk.eta,Equiv.symm_apply_apply]
      exact u
    rfl
  constructor
  · rintro (⟨y,i|p⟩|i|⟨y,t,j⟩|⟨i,j⟩|⟨l,j⟩) b
    · exact (a y (.inl (i,true)) b).trans (a y (.inl (i,false)) b).symm
    · exact a y (.inr p) b
    · rfl
    · simp only [graph,link,check,color]
      split
      · rename_i eq
        obtain ⟨rfl,rfl⟩ := eq
        exact stable _ b
      rfl
    · rfl
    rfl
  rintro (⟨y,t,j⟩|a) b
  · simp only [color]
    split
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      exact (b.ne' (zero j)).elim
    rfl
  rfl

variable [Fintype V] [Fintype E] [Fintype P] [Fintype L] [DecidableEq L]
theorem check_exit (i : Fin m) (x : Fin n) (v : V)
    (t : Tight (w.graph C R S) f d) (zero : ∀ j, d (check x v j) = 0) :
    C.Exit (fun j => f (checkLink x v j)) (w.cp f x v) := by
  intro z a b j
  have h := t.2 _ (confined x v z a b zero) (check x v j) (row i (R.port none))
  simpa [color,check,row] using h

variable {f' : Road n m 9 u h V E P L → ℕ} {d' : City n m 8 r s V L → ℕ}

def raw (f : Road n m e u h V E P L → ℕ) : Board.Rails n E P → ℕ := fun a => f (.inl a)

theorem check_deficit (i : Fin m) (x : Fin n) (v : V)
    (tally : Board.Tally G) (t : Tight (w.graph checker R S) f' d') :
    Board.penalty G (Board.read T (raw f') x) v ≤ ∑ j, d' (check x v j) := by
  by_cases z : (∑ j, d' (check x v j)) = 0
  · have zero (j) : d' (check x v j) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z j (mem_univ _)
    have exactDeg (j) :
        checker.degree (fun a => f' (checkLink x v a)) (w.cp f' x v) j = 2 := by
      have eq := t.1 (check x v j)
      rw [w.degree,zero,add_zero] at eq
      exact eq
    obtain ⟨b,eq⟩ := check_pure exactDeg (check_exit i x v t zero)
    have a (u) : Board.cnt T (raw f') x v u = if u = b then 2 else 0 := by
      rw [w.pin.count tally]
      change (∑ j, w.cp f' x v (u,j) % 2) = _
      cases u <;> cases b <;> simp [eq,choose]
    have l := Board.load_read tally T (raw f') x v
    rw [a,a] at l
    unfold Board.penalty
    dsimp only
    cases b <;> simp at l <;> split_ifs <;> omega
  unfold Board.penalty
  dsimp only
  split_ifs <;> omega
end Fixture.Wiring
