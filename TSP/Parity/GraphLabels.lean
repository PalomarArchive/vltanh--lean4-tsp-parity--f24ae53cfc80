module
public import TSP.Parity.GraphTable

@[expose] public section
noncomputable section
open Finset
namespace TSP.Parity.PortGraph.Layout
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] [DecidableEq V] {G : PortGraph V} {p n : ℕ}
  (L : Layout G p n) (t : Fin p → Fin p → ℕ) (S : Finset (Fin n)) (l : Fin p → ℕ)

theorem sum_pins (z : V → ℕ) (hz : ∀ x ∈ G.free, z x = 0) :
    (∑ x, z x) = ∑ x, z (L.pin x) := by
  rw [L.sum_all z,add_eq_left]
  exact sum_eq_zero fun i _ => sum_eq_zero fun _ h => hz _ (L.mem i h)

def locate (x : V) := if h : x ∈ G.free then none else some (L.full x h).choose

theorem locate_pin (i : Fin p) : L.locate (L.pin i) = some i := by
  have h : L.pin i ∉ G.free := by simp [free,L.one]
  rw [locate,dite_eq_right h,L.inj (L.full _ h).choose_spec]

theorem locate_free {x : V} (h : x ∈ G.free) : L.locate x = none := by simp [locate,h]

def label (x y : V) := if x ∈ L.collect S ∨ y ∈ L.collect S then G.edges x y else
  match L.locate x, L.locate y with
  | some i, some j => t i j
  | _, _ => 0

def portBit (x : V) := (L.locate x).elim 0 l

theorem direct (x y : Fin p) : L.label t S (L.pin x) (L.pin y) = t x y := by
  simp [label,L.outside,L.locate_pin]

theorem label_sym (sym : ∀ x y, t x y = t y x) (x y : V) :
    L.label t S x y = L.label t S y x := by
  simp only [label,or_comm (a:=y ∈ L.collect S),G.symm y x]
  split
  · rfl
  cases L.locate x <;> cases L.locate y <;> first | rfl | exact sym _ _

theorem label_le (le : ∀ x y, t x y ≤ L.e x y) (x y : V) :
    L.label t S x y ≤ G.edges x y := by
  by_cases h : x ∈ G.free
  · simp only [label,L.locate_free h]; split <;> simp
  by_cases u : y ∈ G.free
  · simp only [label,L.locate_free u]; split
    · rfl
    cases L.locate x <;> exact Nat.zero_le _
  obtain ⟨i,rfl⟩ := L.full x h
  obtain ⟨j,rfl⟩ := L.full y u
  rw [L.direct]
  exact le i j

theorem port_le (hl : ∀ x, l x ≤ 1) (x : V) : L.portBit l x ≤ G.ports x := by
  by_cases h : x ∈ G.free
  · simp [portBit,L.locate_free h]
  obtain ⟨i,rfl⟩ := L.full x h
  simp [portBit,L.locate_pin,L.one,hl]

theorem collect_closed {x y : V} (hx : x ∈ G.free) (hy : y ∈ L.collect S)
    (h : 0 < G.edges x y) : x ∈ L.collect S := by
  obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hy
  exact mem_biUnion.mpr ⟨i,hi,L.blocks.closed i _ mem _ hx (by rw [G.symm]; exact h)⟩

theorem mono {x : V} (hx : x ∈ G.free) :
    let w := L.portBit l x + ∑ y, L.label t S x y
    w = 0 ∨ w = 4 := by
  have h : G.ports x = 0 := (mem_filter.mp hx).2
  simp only [portBit,L.locate_free hx,Option.elim_none,zero_add]
  by_cases u : x ∈ L.collect S
  · right
    simpa [label,u,h] using G.degree x
  left
  apply sum_eq_zero
  intro y _
  by_cases a : y ∈ L.collect S
  · have z : G.edges x y = 0 := Nat.eq_zero_of_not_pos fun e => u (L.collect_closed S hx a e)
    simp [label,z,a]
  simp [label,u,a,L.locate_free hx]

theorem load (x : Fin p) :
    L.portBit l (L.pin x) + (∑ y, L.label t S (L.pin x) y) =
      l x + ((∑ j, t x j) + ∑ i ∈ S, L.f x i) := by
  have a (i : Fin n) : (∑ y ∈ L.piece i, L.label t S (L.pin x) y) =
      if i ∈ S then L.f x i else 0 := by
    split
    · next hi =>
      exact sum_congr rfl fun y hy => ite_eq_left
        (Or.inr (mem_biUnion.mpr ⟨i,hi,hy⟩) : L.pin x ∈ L.collect S ∨ y ∈ L.collect S)
    · next hi =>
      apply sum_eq_zero
      intro y hy
      have out : y ∉ L.collect S := by
        intro w
        obtain ⟨j,hj,h⟩ := mem_biUnion.mp w
        exact disjoint_left.mp (L.blocks.sep i j (fun e => hi (e ▸ hj))) hy h
      simp [label,L.outside,out,L.locate_free (L.mem i hy)]
  rw [L.sum_all (L.label t S (L.pin x))]
  simp [portBit,L.locate_pin,L.direct,a]

theorem minority (good : G.Good) : Minority L.e L.f := by
  intro t S l ts tl ll
  let w (x : V) := L.portBit l x + ∑ y, L.label t S x y
  intro u even
  have ev (x : V) : Even (w x) := by
    by_cases h : x ∈ G.free
    · have r : w x = 0 ∨ w x = 4 := L.mono t S l h
      rcases r with r|r <;> rw [r] <;> decide
    obtain ⟨i,rfl⟩ := L.full x h
    unfold w; rw [L.load]; exact even i
  have use := good _ _ (L.label_sym t S ts) (L.label_le t S tl) (L.port_le l ll) ev
  have ports : G.count = p := by
    rw [count,L.sum_pins G.ports (fun x h => (mem_filter.mp h).2)]
    simp [L.one]
  have sum : (∑ x, L.portBit l x) = ∑ i, l i := by
    rw [L.sum_pins _ (fun x h => by simp [portBit,L.locate_free h])]
    simp [portBit,L.locate_pin]
  change min (∑ x, L.portBit l x) (G.count - ∑ x, L.portBit l x) ≤ #{x | w x = 2} at use
  rw [sum,ports,card_filter,L.sum_pins _ (fun x h => by
    have m : w x = 0 ∨ w x = 4 := L.mono t S l h
    split <;> omega)] at use
  rw [card_filter]
  simpa only [w,L.load,u] using use
end TSP.Parity.PortGraph.Layout
