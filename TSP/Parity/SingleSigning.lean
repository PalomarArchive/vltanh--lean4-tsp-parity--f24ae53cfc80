module
public import TSP.Parity.SinglePacking

@[expose] public section
noncomputable section
namespace Single
open Finset Dense.Draw
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2400

/-- In each tree the unpaired socket is the first socket of the middle leaf. -/
def partner (j : Fin 9) (b : Bool) : Fin 19 :=
  if b then ![3,2,5,7,11,10,13,15,18] j else ![0,1,4,6,8,9,12,14,17] j

abbrev Group (l : ℕ) := (Fin (2*l) × Fin 9) ⊕ Fin l
variable {l : ℕ}

def index : Group l × Bool → Stub 19 (2*l)
  | (.inl (i,j),b) => (i,partner j b)
  | (.inr i,b) => (Star.dual l (i,b),16)

def numbering (l : ℕ) : (Group l × Bool) ≃ Stub 19 (2*l) :=
  Equiv.ofBijective index ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    have pin : ∀ i j a b, partner i a = partner j b → i = j ∧ a = b := by decide +kernel
    have diff : ∀ i a, partner i a ≠ 16 := by decide +kernel
    rintro ⟨⟨i,j⟩|i,a⟩ ⟨⟨u,v⟩|u,b⟩
    · simp only [index,Prod.mk.injEq]
      rintro ⟨rfl,h⟩
      obtain ⟨rfl,rfl⟩ := pin _ _ _ _ h
      exact ⟨rfl,rfl⟩
    · simp [index,diff]
    · simp [index,Ne.symm (diff v b)]
    simp [index],by simp [Stub,Group]; omega⟩)

def branchSign (s : Pins) : Fin 9 → Bool :=
  ![!(s 0),!(s 3),!(s 8),!(s 11),!(s 16),false,true,true,false]
def portSign (s : Pins) : Fin 3 → Bool := ![true,false,s 16]

theorem local_balance (s : Pins) (h : ∀ j, s (partner j false) ≠ s (partner j true))
    (d : Bool) (i : Fin 10) :
    load (fun j => (s j == d).toNat) (fun j => (branchSign s j == d).toNat)
      (fun j => (portSign s j == d).toNat) i = 2 := by
  have sum (a b : Bool) (h : a ≠ b) : (a == d).toNat + (b == d).toNat = 1 := by
    cases a <;> cases b <;> cases d <;> first | contradiction | rfl
  have inv (a : Bool) : (a == d).toNat + ((!a) == d).toNat = 1 := by
    cases a <;> cases d <;> rfl
  have p (j : Fin 9) := sum _ _ (h j)
  have p0 : (s 0 == d).toNat + (s 3 == d).toNat = 1 := p 0
  have p1 : (s 1 == d).toNat + (s 2 == d).toNat = 1 := p 1
  have p2 : (s 4 == d).toNat + (s 5 == d).toNat = 1 := p 2
  have p3 : (s 6 == d).toNat + (s 7 == d).toNat = 1 := p 3
  have p4 : (s 8 == d).toNat + (s 11 == d).toNat = 1 := p 4
  have p5 : (s 9 == d).toNat + (s 10 == d).toNat = 1 := p 5
  have p6 : (s 12 == d).toNat + (s 13 == d).toNat = 1 := p 6
  have p7 : (s 14 == d).toNat + (s 15 == d).toNat = 1 := p 7
  have p8 : (s 17 == d).toNat + (s 18 == d).toNat = 1 := p 8
  have := inv (s 0)
  have := inv (s 3)
  have := inv (s 8)
  have := inv (s 11)
  have := inv (s 16)
  have : d.toNat + (!d).toNat = 1 := by cases d <;> decide
  fin_cases i <;> simp [load,branchSign,portSign] <;> omega

abbrev UnitPair (l : ℕ) := Bool × (Fin (2*l) ⊕ Fin l)
def endpoints : UnitPair l × Bool → Port (2*l)
  | ((b,.inl i),a) => ((b,i),if a then 0 else 1)
  | ((b,.inr i),a) => ((b,Star.dual l (i,a)),2)

def pairs (l : ℕ) : (UnitPair l × Bool) ≃ Port (2*l) :=
  Equiv.ofBijective endpoints ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    rintro ⟨⟨b,i|i⟩,u⟩ ⟨⟨d,j|j⟩,v⟩
    all_goals cases u <;> cases v <;> simp [endpoints],
    by simp [UnitPair,Port,Row]; omega⟩)

theorem assign (s : Port (2*l) → Bool)
    (opp : ∀ i, s (pairs l (i,false)) ≠ s (pairs l (i,true))) :
    ∃ e : Star.Port (3*(2*l)) ≃ Port (2*l), ∀ p, s (e p) = p.1 := by
  let e : Fin (3*(2*l)) ≃ UnitPair l := Fintype.equivOfCardEq (by simp [UnitPair]; omega)
  let swap : Equiv.Perm (UnitPair l × Bool) :=
    ⟨fun (i,b) => (i,b ^^ s (pairs l (i,false))),
     fun (i,b) => (i,b ^^ s (pairs l (i,false))),
     by rintro ⟨i,b⟩; simp,by rintro ⟨i,b⟩; simp⟩
  refine ⟨(Equiv.prodComm _ _).trans ((Equiv.prodCongr e (Equiv.refl _)).trans
    (swap.trans (pairs l))),?_⟩
  rintro ⟨b,j⟩
  change s (pairs l (e j,b ^^ s (pairs l (e j,false)))) = b
  have h := opp (e j)
  cases b <;> cases a : s (pairs l (e j,false)) <;> cases u : s (pairs l (e j,true)) <;>
    simp_all only [Bool.xor_false,Bool.xor_true,Bool.not_true,Bool.not_false,ne_eq,not_true_eq_false]

def localPins {k : ℕ} (π : Pairing 19 k) (x : Bank 19 k) (r : Row k) : Pins :=
  fun j => x (if r.1 then (r.2,j) else π.symm (r.2,j))
def paint {k : ℕ} (π : Pairing 19 k) (x : Bank 19 k) : Link k → Bool
  | .inl (.inl e) => x e
  | .inl (.inr (r,i)) => branchSign (localPins π x r) i
  | .inr (r,i) => portSign (localPins π x r) i

theorem signing (π : Pairing 19 (2*l)) : Nonempty (Board.Signed (shape π) (3*(2*l))) := by
  let e := numbering l
  obtain ⟨u,v,match',hu,hv⟩ := Star.halving ((e.trans π).trans e.symm)
  let x : Bank 19 (2*l) := fun s => u (e.symm s)
  have paired (b : Bool) (g : Group l) :
      localPins π x (b,(index (g,false)).1) (index (g,false)).2 ≠
      localPins π x (b,(index (g,true)).1) (index (g,true)).2 := by
    have eq (d : Bool) : localPins π x (b,(index (g,d)).1) (index (g,d)).2 =
        if b then u (g,d) else v (g,d) := by
      change u (e.symm (if b then e (g,d) else π.symm (e (g,d)))) = _
      cases b
      · rw [match']; simp
      simp
    rw [eq,eq]
    cases b
    · exact hv _
    exact hu _
  let s := paint π x
  have opp (i : UnitPair l) : s (.inr (pairs l (i,false))) ≠ s (.inr (pairs l (i,true))) := by
    rcases i with ⟨b,i|i⟩
    · exact Bool.false_ne_true
    exact paired b (.inr i)
  obtain ⟨slot,pol⟩ := assign (fun p => s (.inr p)) opp
  refine ⟨s,slot,pol,?_⟩
  rintro d ⟨⟨b,i⟩,j⟩
  exact local_balance (localPins π x (b,i)) (fun r => paired b (.inl (i,r))) d j
end Single
