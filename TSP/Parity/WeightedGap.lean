module
public import TSP.Parity.WeightedOrder
public import TSP.Parity.TreeMetric

@[expose] public section
noncomputable section
namespace Weighted
open Journey Board
set_option maxHeartbeats 1400000
variable {X : Type} [Fintype X] [DecidableEq X] {N p q H U : ℕ}
  {yes no : Prop} {d : X → X → ℕ} {x : X}

def scale (p H N : ℕ) := p * (H * extra N) + 1

theorem compare (e : X ≃ Fin N) (hd : Metric d)
    (gap0 : Separates p q H U yes no (Tour x) (fun o => fare d x o x)) (y : X) :
    let L := scale p H N
    Separates p q H (L*U + H*extra N) yes no (Order (x,x) (x,y))
      (fun o => fare (distance e L d) (x,x) o (x,y)) := by
  intro L
  apply gap
  · intro h
    obtain ⟨l,o,c⟩ := gap0.1 h
    obtain ⟨r,o',c'⟩ := lift (L:=L) e hd x y l o
    refine ⟨r,o',(Nat.mul_le_mul_left H c').trans ?_⟩
    rw [mul_add, mul_left_comm H L]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left L c) _
  intro h l o
  obtain ⟨r,o',c⟩ := project (L:=L) e hd x y l o
  have t := gap0.2.1 h r o'
  calc
    p*(L*U + H*extra N) = L*(p*U) + p*(H*extra N) := by ring
    _ < L*(p*U)+L := Nat.add_lt_add_left (Nat.lt_succ_self _) _
    _ = L*(p*U+1) := by ring
    _ ≤ L*(q*(H*fare d x r x)) := Nat.mul_le_mul_left L t
    _ = q*(H*(L*fare d x r x)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left q (Nat.mul_le_mul_left H c)

/-- The weighted graph of maximum degree three in Lemma `lem:split`.
The endpoints can be any distinct positions in the first row with
the initial position at the diagonal. -/
theorem preserve (e : X ≃ Fin N) (hd : Metric d)
    (gap0 : Separates p q H U yes no (Tour x) (fun o => fare d x o x)) (y : X) (ne : x ≠ y) :
    let L := scale p H N
    let D := distance e L d
    let V := L*U + H*extra N
    Realizes (Adj e) D ∧
    Separates p q H V yes no (Tour (x,x)) (fun o => fare D (x,x) o (x,x)) ∧
    Separates p q H V yes no (Path (x,x) (x,y)) (fun o => fare D (x,x) o (x,y)) := by
  intro L D V
  refine ⟨realizes e hd,?_,?_⟩
  · have a : Tour (x,x) = Order (x,x) (x,x) := by
      funext l; simp [Order,Tour]
    rw [a]; exact compare e hd gap0 x
  · have a : Journey.Path (x,x) (x,y) = Order (x,x) (x,y) := by
      funext l; simp [Order,Journey.Path,ne]
    rw [a]; exact compare e hd gap0 y
end Weighted

namespace Dense.Tree
open Board Weighted Journey
set_option synthInstance.maxSize 4096

/-- The mixed template and its weighted graph for Theorem `thm:hardness`. -/
theorem weighted (p q : ℕ) (ratio : 95131*p < 96552*q) :
    ∃ l : ℕ, 4 < l+1 ∧ ∀ D : ℕ, 0 < D → ∀ N : ℕ, ∃ t : ℕ, N < t ∧
    ∃ (V E P : Type) (_ : Fintype V) (_ : Fintype E) (_ : Fintype P)
      (_ : DecidableEq V) (_ : DecidableEq E) (_ : DecidableEq P)
      (G : Shape V E P) (T : Signed G (2*(t*D))),
      ∀ {m n : ℕ}, 0 < m → ∀ I : Star.XOR m n D,
      let r := l+1
      let M := 4*t*m
      let c := Fintype.card (City n M l V)
      let L := scale p 1421 c
      let U := L*((95131*r+2845)*M) + 1421*extra c
      let yes := ∃ d, r*Star.errors I d ≤ m
      let no := ∀ d, r*m ≤ 2*r*Star.errors I d + 2*m
      let d := matrix (Board.graph T (Star.balanceXOR I t) l) (Star.rounds M r)
      let x : City n M l V := root
      ∃ y, x ≠ y ∧ ∀ e : City n M l V ≃ Fin c,
        let D' := distance e L d
        Realizes (Adj e) D' ∧
        Separates p q 1421 U yes no (Tour (x,x)) (fun o => fare D' (x,x) o (x,x)) ∧
        Separates p q 1421 U yes no (Path (x,x) (x,y)) (fun o => fare D' (x,x) o (x,y)) := by
  obtain ⟨l,hl,large⟩ := reduction p q ratio
  refine ⟨l,hl,fun D hd N => ?_⟩
  obtain ⟨t,ht,V,E,P,fv,fe,fp,dv,de,dp,G,T,h⟩ := large D hd N
  refine ⟨t,ht,V,E,P,fv,fe,fp,dv,de,dp,G,T,?_⟩
  intro m n hm I r M c L U yes no d x
  have b := h hm I
  have pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hm
  let y : City n M l V := .inl (Board.center ⟨0,pos⟩)
  have ne : x ≠ y := by simp [x,root,y,Board.center]
  exact ⟨y,ne,fun e => preserve e b.1 b.2.2.2.2.1 y ne⟩
end Dense.Tree
