module
public import TSP.Parity.DenseCount
public import TSP.Parity.BoundarySpec

@[expose] public section
noncomputable section
open Finset
namespace Dense

abbrev Column := Fin 499 ⊕ Fin 141
def arms : Column → ℕ := Sum.elim (fun _ => 4) (fun _ => 6)

theorem arm_size (i : Column) : arms i = 4 ∨ arms i = 6 := by
  cases i
  · exact .inl rfl
  · exact .inr rfl

abbrev Index (k : ℕ) := Fin k × Column
abbrev Pins (i : Column) := Fin (arms i) × Bool × Fin 3

/-- A fixed numbering of the sockets of a group, independent of the matching. -/
def socket : (Σ i : Column, Pins i) ≃ Fin 17052 := Fintype.equivOfCardEq (by
  have pins (i : Column) : Fintype.card (Pins i) = arms i * 6 := by simp [Pins]
  rw [Fintype.card_sigma]
  simp_rw [pins]
  rw [Fintype.sum_sum_type]
  simp [arms])

variable {k : ℕ}

def position (k : ℕ) : (Σ i : Index k, Pins i.2) ≃ Stub k where
  toFun a := (a.1.1, socket ⟨a.1.2, a.2⟩)
  invFun a := ⟨(a.1, (socket.symm a.2).1), (socket.symm a.2).2⟩
  left_inv := by
    rintro ⟨⟨g,i⟩,p⟩
    exact congrArg (fun z : Σ i : Column, Pins i => (⟨(g,z.1),z.2⟩ : Σ i : Index k, Pins i.2))
      (socket.symm_apply_apply ⟨i,p⟩)
  right_inv := by rintro ⟨g,e⟩; simp

def unpack (k : ℕ) : Bank k ≃ ((i : Index k) → Block.Bits (arms i.2)) :=
  ((Equiv.arrowCongr (position k).symm (Equiv.refl Bool)).trans
    (Equiv.piCurry fun (i : Index k) (_ : Pins i.2) => Bool)).trans
      (Equiv.piCongrRight fun _ =>
        (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.curry _ _ _))

theorem weight_blocks (s : Bank k) :
    weight s = ∑ i, Block.ones (unpack k s i) := by
  rw [weight,support,card_filter,← Equiv.sum_comp (position k),Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp only [Block.ones,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
  change (if s (position k ⟨i,a,b,j⟩) then 1 else 0) = (s (position k ⟨i,a,b,j⟩)).toNat
  cases s (position k ⟨i,a,b,j⟩) <;> rfl

/-- A completion chooses an even hub mask independently in each block. -/
abbrev Masks (k : ℕ) := (i : Index k) → {e : List ℕ // e ∈ Block.masks (arms i.2)}

def mixed (s : Bank k) (e : Masks k) :=
  ∑ i, Block.mixed (unpack k s i) (e i).val

def ports (s : Bank k) (e : Masks k) :=
  ∑ i, Block.ports (unpack k s i) (e i).val

def Good (π : Pairing k) : Prop :=
  ∀ s t : Bank k, agrees π s t → ∀ e f : Masks k,
    let d := ports s e + ports t f
    min d (5684*k-d) ≤ mixed s e + mixed t f

def bad (s t : Bank k) : Prop :=
  ∃ e f : Masks k, mixed s e + mixed t f < ports s e + ports t f ∧
    mixed s e + mixed t f < 2842*k

def price (x z v : ℝ) (s : Bank k) := ∏ i, Block.value x z v (unpack k s i)

def W (x z v : ℝ) (h : ℕ) := ∑ s : Block.Bits h, Block.value x z v s

theorem price_sum (x z v : ℝ) (k : ℕ) :
    (∑ s : Bank k, price x z v s) = (W x z v 4 ^ 499 * W x z v 6 ^ 141)^k := by
  let f (i : Index k) (s : Block.Bits (arms i.2)) := Block.value x z v s
  have ht : (∑ s : Bank k, price x z v s) = ∏ i : Index k, W x z v (arms i.2) := by
    rw [show (∏ i : Index k, W x z v (arms i.2)) = ∏ i, ∑ a, f i a from rfl,
      Fintype.prod_sum f]
    exact Fintype.sum_equiv (unpack k) _ _ (fun _ => rfl)
  rw [ht, Fintype.prod_prod_type]
  simp only [Fintype.prod_sum_type,arms,Sum.elim_inl,Sum.elim_inr,prod_const,
    card_univ,Fintype.card_fin]
end Dense
