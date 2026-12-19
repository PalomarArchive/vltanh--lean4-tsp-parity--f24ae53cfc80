module
public import TSP.Parity.SingleSigning

@[expose] public section
noncomputable section
namespace Single
open Dense.Draw
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2500
variable {k D p q l t : ℕ}

theorem metric {π : Pairing 19 (2*k)} (hg : Good π) (ht : Thin π (l+1))
    (eq : 2*(t*D) = 3*(2*k)) (positive : 0 < t)
    (sep : p*(68*(l+1)+4)+q*92 < q*(69*(l+1))) :
    ∃ T : Board.Signed (shape π) (2*(t*D)), ∀ {m n : ℕ}, 0 < m → ∀ I : Star.XOR m n D,
      Board.Output p q 1 68 4 l t T I := by
  have signed : ∀ a, a = 3*(2*k) → ∃ T : Board.Signed (shape π) a,
      ∀ b : Bool, Board.Sparse (shape π) (fun e => T.sign e == b) (l+1) (2*k) := by
    rintro _ rfl
    obtain ⟨T⟩ := signing π
    exact ⟨T,sparse ht T⟩
  obtain ⟨T,thin⟩ := signed _ eq
  refine ⟨T,?_⟩
  intro m n hm I
  have balance := Star.size (Star.balanceXOR I t)
  rw [eq] at balance
  have vertex : Fintype.card (Vertex (2*k)) = 20*(2*k) := by simp [Vertex,Row]; ring
  have rail : Fintype.card (Edge (2*k)) + Fintype.card (Port (2*k)) = 43*(2*k) := by
    simp [Edge,Port,Row,Stub]; ring
  apply Board.output (C:=92) (tally π) (exits π) (good_shape hg) T thin (by positivity) I
  · rw [vertex]; nlinarith only [balance,Nat.zero_le (k*n)]
  · rw [rail]; nlinarith only [balance,Nat.zero_le (k*n)]
  · nlinarith only [balance,Nat.zero_le (k*n)]
  · rw [Board.baseline,vertex]; nlinarith only [balance]
  · nlinarith only [balance]
  · rw [Board.error,vertex]; nlinarith only [balance]
  · exact sep

/-- Tour and prescribed path gaps below 69/68 for some shape (`thm:hardness`).
The proof builds its witness from three-port trees. -/
theorem reduction (p q : ℕ) (ratio : 68*p < 69*q) : Board.Reduction p q 1 68 4 := by
  obtain ⟨l,hl,sep⟩ := Board.separate (H:=1) (A:=68) (B:=4) (C:=92) ratio
  refine ⟨l,hl,fun D hd N => ?_⟩
  obtain ⟨K,large⟩ := graph (l+1)
  let s := K+N+1
  have pos : N < 3*s := by unfold s; omega
  have big : K ≤ s*D := (show K ≤ s by unfold s; omega).trans (Nat.le_mul_of_pos_right s hd)
  obtain ⟨π,hg,ht⟩ := large (2*(s*D)) (by omega)
  obtain ⟨T,proof⟩ := metric hg ht (t:=3*s) (D:=D) (by ring) (by omega) sep
  exact ⟨3*s,pos,Vertex (2*(s*D)),Edge (2*(s*D)),Port (2*(s*D)),inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,shape π,T,proof⟩
end Single
