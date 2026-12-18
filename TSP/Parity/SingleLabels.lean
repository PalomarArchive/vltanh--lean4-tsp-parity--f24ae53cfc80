module
public import TSP.Parity.SingleShape

@[expose] public section
noncomputable section
namespace Single
open Dense.Draw Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

theorem force (a b c d : Bool) (h : (a.toNat+b.toNat+c.toNat+d.toNat)%2 = 0) :
    d = (a ^^ b ^^ c) ∧
    (if a.toNat+b.toNat+c.toNat+d.toNat = 2 then 1 else 0) = split a b c := by
  revert a b c d
  decide +kernel

theorem result (s : Pins) (p : Marks) (t : Fin 9 → Bool)
    (h : ∀ i, load (Bool.toNat ∘ s) (Bool.toNat ∘ t) (Bool.toNat ∘ p) i % 2 = 0) :
    ok (pack s p) ∧ mixed (pack s p) =
      ∑ i, if load (Bool.toNat ∘ s) (Bool.toNat ∘ t) (Bool.toNat ∘ p) i = 2 then 1 else 0 := by
  have a := force (s 0) (s 1) (s 2) (t 0) (h 0)
  have b := force (s 3) (s 4) (s 5) (t 1) (h 1)
  have c := force (s 8) (s 9) (s 10) (t 2) (h 2)
  have d := force (s 11) (s 12) (s 13) (t 3) (h 3)
  have f := force (s 16) (s 17) (s 18) (t 4) (h 4)
  have g := force (t 0) (t 1) (p 0) (t 5) (h 5)
  have i := force (t 2) (t 3) (p 1) (t 6) (h 6)
  have j := force (t 5) (s 6) (s 7) (t 7) (h 7)
  have l := force (t 6) (s 14) (s 15) (t 8) (h 8)
  have m := force (t 8) (t 4) (p 2) (t 7) (h 9)
  constructor
  · have v := j.1.symm.trans m.1
    rw [l.1,i.1,g.1,a.1,b.1,c.1,d.1,f.1] at v
    exact v
  let w := fun i => if load (Bool.toNat ∘ s) (Bool.toNat ∘ t) (Bool.toNat ∘ p) i = 2 then 1 else 0
  have eq : w = ![split (s 0) (s 1) (s 2),
    split (s 3) (s 4) (s 5),
    split (s 8) (s 9) (s 10),
    split (s 11) (s 12) (s 13),
    split (s 16) (s 17) (s 18),
    split (t 0) (t 1) (p 0),
    split (t 2) (t 3) (p 1),
    split (t 5) (s 6) (s 7),
    split (t 6) (s 14) (s 15),
    split (t 8) (t 4) (p 2)] := by
    funext u; fin_cases u
    · exact a.2
    · exact b.2
    · exact c.2
    · exact d.2
    · exact f.2
    · exact g.2
    · exact i.2
    · exact j.2
    · exact l.2
    · exact m.2
  change _ = ∑ u, w u
  rw [eq]
  simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,
    Finset.sum_empty]
  rw [l.1,i.1,g.1,a.1,b.1,c.1,d.1,f.1]
  simp only [mixed,pack,middle,side,outer,leaf,graft,fork,port,socket]
  omega

variable {k : ℕ} {π : Pairing 19 k}

def bank (π : Pairing 19 k) (a : Link k → Bool) (b : Bool) : Bank 19 k :=
  fun u => a (pin π (b,u.1) u.2)
def choices (a : Link k → Bool) (b : Bool) : Choices k :=
  fun i j => a (out (b,i) j)

theorem fits (π : Pairing 19 k) (a : Link k → Bool) :
    agrees π (bank π a true) (bank π a false) := by
  intro e
  simp [bank,pin]

theorem good_shape (good : Good π) : Board.Good (shape π) := by
  intro a h
  let w := fun v => if (shape π).load (fun e => (a e).toNat) v = 2 then 1 else 0
  have r (b : Bool) (i : Fin k) :
      ok (state (bank π a b) (choices a b) i) ∧
      mixed (state (bank π a b) (choices a b) i) = ∑ j, w ((b,i),j) :=
    result (fun j => a (pin π (b,i) j)) (choices a b i) (a ∘ twig (b,i)) (fun j => h ((b,i),j))
  have t := good _ _ (fits π a) (choices a true) (choices a false)
    (fun i => (r true i).1) (fun i => (r false i).1)
  have eq (b : Bool) : penalty (bank π a b) (choices a b) = ∑ i, ∑ j, w ((b,i),j) :=
    sum_congr rfl fun i _ => (r b i).2
  rw [eq,eq] at t
  dsimp only
  rw [Board.mixed,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_bool]
  have n : Fintype.card (Port k) = 6*k := by simp [Port,Row]; ring
  rw [n]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  exact t
end Single
