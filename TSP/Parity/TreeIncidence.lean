module
public import TSP.Parity.TreeSigning

@[expose] public section
noncomputable section
namespace Dense.Tree
open Finset
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
variable {k : ℕ}

theorem foot_pin (b : Bool) (a : Arm k) (j : Bool) (t : Fin 3) :
    foot b (position k ⟨a.1,a.2,j,t⟩) = leaf b a j := by
  unfold foot; rw [Equiv.symm_apply_apply]

private theorem pin_sum (π : Pairing k) (b : Bool) (f : Link k → ℕ) (z : Vertex k → ℕ) :
    (∑ a, ∑ j, (∑ t, f (pin π b a j t)) * z (leaf b a j)) =
      ∑ s, f (.inl (.inl s)) * z (foot b (if b then s else π s)) := by
  let e := (position k).trans (if b then Equiv.refl _ else π.symm)
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun g _ => sum_congr rfl fun i _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  cases b <;> simp only [e,pin,Equiv.trans_apply,Equiv.refl_apply,Bool.false_eq_true,↓reduceIte]
  · rw [Equiv.apply_symm_apply π]; exact congrArg (fun v => _ * z v) (foot_pin false ⟨(g,i),a⟩ j t).symm
  · exact congrArg (fun v => _ * z v) (foot_pin true ⟨(g,i),a⟩ j t).symm

private theorem hub_sum (π : Pairing k) (b : Bool) (f : Link k → ℕ) (z : Vertex k → ℕ) :
    (∑ u, load π f (hub b u) * z (hub b u)) =
      (∑ a, f (branch b a) * z (hub b (center a))) +
        ∑ g, ∑ i, f (bridge b g i) * (z (hub b (g,.inr (i,false))) + z (hub b (g,.inr (i,true)))) := by
  rw [Fintype.sum_sigma,Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,add_assoc,← sum_add_distrib]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    change (∑ j, f (branch b (four g i j))) * _ = _
    rw [sum_mul]
    rfl
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  change _ = (∑ j : Fin 6, f (branch b (six g i j)) * z (hub b (center (six g i j)))) + _
  rw [Fin.sum_univ_six]
  simp only [hub,load, Bool.false_eq_true, ↓reduceIte,Fin.sum_univ_three,center,six,branch,bridge]
  norm_num
  ring

theorem tally (π : Pairing k) : Board.Tally (shape π) := by
  intro f z
  have side (b : Bool) : (∑ v, load π f (b,v) * z (b,v)) =
      (∑ s, f (.inl (.inl s)) * z (foot b (if b then s else π s))) +
      (∑ a, ∑ j, f (twig b a j) * (z (leaf b a j) + z (node b a))) +
      (∑ a, f (branch b a) * (z (node b a) + z (hub b (center a)))) +
      (∑ g, ∑ i, f (bridge b g i) * (z (hub b (g,.inr (i,false))) + z (hub b (g,.inr (i,true))))) +
      (∑ a, f (.inr (b,a)) * z (node b a)) := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
    change (∑ a, ∑ j, (f (twig b a j) + ∑ t, f (pin π b a j t)) * z (leaf b a j)) +
      ((∑ a, (f (.inr (b,a)) + f (branch b a) + ∑ j, f (twig b a j)) * z (node b a)) +
        (∑ u, load π f (hub b u) * z (hub b u))) = _
    rw [hub_sum,← pin_sum]
    simp only [add_mul,mul_add,sum_mul,sum_add_distrib]
    exact (show ∀ a b c d e f g h : ℕ, a+b+((c+d+e)+(f+(g+h))) = b+(a+e)+(d+f)+(g+h)+c by
      intros; omega) _ _ _ _ _ _ _ _
  change (∑ v, load π f v * z v) =
    (∑ e, f (.inl e) * (z (left e) + z (right π e))) + ∑ p, f (.inr p) * z (node p.1 p.2)
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  conv_rhs => rw [Fintype.sum_prod_type (fun e : Bool × _ => f (.inl (.inr e)) * _),
    Fintype.sum_prod_type (fun p : Bill.Port k => f (.inr p) * _)]
  simp only [side,Fintype.sum_bool,Bool.false_eq_true,↓reduceIte,Fintype.sum_sum_type,
    Fintype.sum_prod_type,left,right,twig,branch,bridge,mul_add,sum_add_distrib]
  ac_rfl

end Dense.Tree
