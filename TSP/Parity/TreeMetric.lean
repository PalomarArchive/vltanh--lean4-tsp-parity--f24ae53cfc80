module
public import TSP.Parity.BoardMetric
public import TSP.Parity.TreeLabels
public import TSP.Parity.TreePacking

@[expose] public section
noncomputable section
namespace Dense.Tree
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
variable {k D p q l t : ℕ}

theorem rail_card (k : ℕ) : Fintype.card (Edge k) + Fintype.card (Bill.Port k) = 40070*k := by
  simp only [Edge, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum,
    Fintype.card_fin, arm_card]
  omega

theorem metric {π : Pairing k} (hg : Good π) (ht : Thin π (l+1)) (eq : 2*(t*D) = 2842*k)
    (ok : 0 < t) (sep : p*(95131*(l+1)+2845)+q*128736 < q*(96552*(l+1))) :
    ∃ T : Board.Signed (shape π) (2*(t*D)), ∀ {m n : ℕ}, 0 < m → ∀ I : Star.XOR m n D,
      Board.Output p q 1421 95131 2845 l t T I := by
  have paint : ∀ a, a = 2842*k → ∃ T : Board.Signed (shape π) a,
      ∀ b : Bool, Board.Sparse (shape π) (fun e => T.sign e == b) (l+1) k := by
    rintro _ rfl
    obtain ⟨T⟩ := signing π
    exact ⟨T,sparse ht T⟩
  obtain ⟨T,thin⟩ := paint _ eq
  refine ⟨T,?_⟩
  intro m n hm I
  have balance := Star.size (Star.balanceXOR I t)
  rw [eq] at balance
  apply Board.output (C:=128736) (tally π) (exit π) (good hg) T thin (by positivity) I
  · rw [vertex_card]; nlinarith only [balance,Nat.zero_le (k*n)]
  · rw [rail_card]; nlinarith only [balance,Nat.zero_le (k*n)]
  · nlinarith only [balance,Nat.zero_le (k*n)]
  · rw [Board.baseline,vertex_card]; nlinarith only [balance]
  · nlinarith only [balance]
  · rw [Board.error,vertex_card]; nlinarith only [balance]
  · exact sep

/-- Tour and prescribed path gaps below 96552/95131 for some shape (`thm:hardness`).
The proof builds its witness from four-port and six-port trees. -/
theorem reduction (p q : ℕ) (ratio : 95131*p < 96552*q) :
    Board.Reduction p q 1421 95131 2845 := by
  obtain ⟨l,hl,sep⟩ := Board.separate (H:=1421) (A:=95131) (B:=2845) (C:=128736) ratio
  refine ⟨l,hl,fun D hd N => ?_⟩
  obtain ⟨K,large⟩ := Dense.graph (l+1)
  let s := K+N+1
  have pos : N < 1421*s := by unfold s; omega
  obtain ⟨π,hg,ht⟩ := large (s*D) ((show K ≤ s by unfold s; omega).trans
    (Nat.le_mul_of_pos_right s hd))
  obtain ⟨T,proof⟩ := metric hg ht (t:=1421*s) (D:=D) (by ring) (by omega) sep
  exact ⟨1421*s,pos,Vertex (s*D),Edge (s*D),Bill.Port (s*D),inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,shape π,T,proof⟩
end Dense.Tree
