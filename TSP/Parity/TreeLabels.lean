module
public import TSP.Parity.TreeSigning

@[expose] public section
noncomputable section
namespace Dense.Tree
open Finset
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048
variable {k h : ℕ} {π : Pairing k} {a : Link k → Bool}

def boundary (π : Pairing k) (a : Link k → Bool) (b : Bool) : Bank k :=
  fun s => a (.inl (.inl (if b then s else π.symm s)))

def socketBits (π : Pairing k) (a : Link k → Bool) (b : Bool) :=
  unpack k (boundary π a b)

def branchBits (a : Link k → Bool) (b : Bool) (i : Index k) (j : Fin (arms i.2)) :=
  a (branch b ⟨i,j⟩)

def mask (e : Fin h → Bool) := List.ofFn fun j => (e j).toNat
def flag (n : ℕ) := if n = 2 then 1 else 0
def partialFlag (n : ℕ) := if n = 1 ∨ n = 2 then 1 else 0
def hubCost (h : ℕ) (es : List ℕ) :=
  if h = 4 then flag es.sum else partialFlag (es.take 3).sum + partialFlag (es.drop 3).sum

def mixedAt (π : Pairing k) (a : Link k → Bool) (v : Vertex k) :=
  flag (load π (fun e => (a e).toNat) v)

private theorem four_rules : ∀ e : Fin 4 → Bool, (∑ j, (e j).toNat) % 2 = 0 →
    mask e ∈ Block.masks 4 ∧ hubCost 4 (mask e) = flag (∑ j, (e j).toNat) := by
  decide +kernel

def tri (e : Fin 6 → Bool) (p : Bool) (d : Bool) :=
  p.toNat + ∑ j : Fin 3, (e (if d then ⟨j.val+3,by omega⟩ else ⟨j.val,by omega⟩)).toNat

private theorem six_rules : ∀ (e : Fin 6 → Bool) (p : Bool),
    tri e p false % 2 = 0 → tri e p true % 2 = 0 →
    mask e ∈ Block.masks 6 ∧ hubCost 6 (mask e) =
      ∑ d, flag (tri e p d) := by
  decide +kernel

def junctions (π : Pairing k) (a : Link k → Bool) (b : Bool) : Index k → ℕ
  | (g,.inl i) => mixedAt π a (hub b (g,.inl i))
  | (g,.inr i) => ∑ d, mixedAt π a (hub b (g,.inr (i,d)))

theorem hub_rules (ha : Board.Even (shape π) a) (b : Bool) (i : Index k) :
    mask (branchBits a b i) ∈ Block.masks (arms i.2) ∧
    hubCost (arms i.2) (mask (branchBits a b i)) = junctions π a b i := by
  rcases i with ⟨g,i|i⟩
  · exact four_rules (branchBits a b (g,.inl i)) (ha (hub b (g,.inl i)))
  · exact six_rules (branchBits a b (g,.inr i)) (a (bridge b g i))
      (ha (hub b (g,.inr (i,false)))) (ha (hub b (g,.inr (i,true))))

private theorem leaf_rule : ∀ (s : Block.Leaf) (u : Bool),
    (u.toNat + Block.weight s) % 2 = 0 →
    u.toNat = Block.weight s % 2 ∧ Block.split s = flag (u.toNat + Block.weight s) := by
  decide +kernel

theorem leaf_rules (ha : Board.Even (shape π) a) (b : Bool) (u : Arm k) (j : Bool) :
    let s := socketBits π a b u.1 u.2 j
    (a (twig b u j)).toNat = Block.weight s % 2 ∧
    Block.split s = mixedAt π a (leaf b u j) :=
  leaf_rule _ _ (ha (leaf b u j))

private theorem zipMask (s : Block.Bits h) (e : Fin h → Bool) :
    Bill.totals s (mask e) = List.ofFn (fun j => Block.pair (s j) + (e j).toNat) := by
  apply List.ext_getElem (by simp [Bill.totals,mask,Block.counts])
  intro i hi hj
  simp [Bill.totals,mask,Block.counts]

private theorem node_rule : ∀ (p : Bool) (n : ℕ), n ≤ 3 → (p.toNat + n) % 2 = 0 →
    decide (n % 2 = 1) = p ∧ partialFlag n = flag (p.toNat+n) := by
  intro p n h he
  cases p <;> simp [partialFlag,flag] at * <;> split_ifs <;> omega

theorem node_rules (ha : Board.Even (shape π) a) (b : Bool) (u : Arm k) :
    let s := socketBits π a b u.1
    let e := branchBits a b u.1
    Bill.bit s (mask e) u.2 = a (.inr (b,u)) ∧
    partialFlag (Block.pair (s u.2) + (e u.2).toNat) = mixedAt π a (node b u) := by
  let s := socketBits π a b u.1
  let e := branchBits a b u.1
  let p := a (.inr (b,u))
  have eq : load π (fun t => (a t).toNat) (node b u) =
      p.toNat + (Block.pair (s u.2) + (e u.2).toNat) := by
    have g : (∑ j, (a (twig b u j)).toNat) = Block.pair (s u.2) :=
      sum_congr rfl fun j _ => (leaf_rules ha b u j).1
    change p.toNat + (e u.2).toNat + _ = _
    rw [g]; omega
  have bd : ∀ (x : Block.Arm) (z : Bool), Block.pair x + z.toNat ≤ 3 := by decide +kernel
  have en := ha (node b u)
  change load π (fun t => (a t).toNat) (node b u) % 2 = 0 at en
  rw [eq] at en
  have r := node_rule p _ (bd (s u.2) (e u.2)) en
  change Bill.bit s (mask e) u.2 = p ∧ _ = flag (load π (fun t => (a t).toNat) (node b u))
  rw [eq]
  refine ⟨?_,r.2⟩
  simp only [Bill.bit,zipMask,List.getD_eq_getElem?_getD,List.getElem?_ofFn,u.2.isLt,
    ↓reduceDIte,Option.getD_some]
  exact r.1

def labeling (ha : Board.Even (shape π) a) : Bill.Label π where
  bank := boundary π a
  mask := fun b i => ⟨_,(hub_rules ha b i).1⟩
  valid := fun e => by simp [boundary]

theorem block_eq (ha : Board.Even (shape π) a) (b : Bool) (i : Index k) :
    Block.mixed (socketBits π a b i) (mask (branchBits a b i)) =
      (∑ j, ∑ d, mixedAt π a (leaf b ⟨i,j⟩ d)) +
      (junctions π a b i + ∑ j, mixedAt π a (node b ⟨i,j⟩)) := by
  let s := socketBits π a b i
  let e := branchBits a b i
  have hs : Block.splits s = ∑ j, ∑ d, mixedAt π a (leaf b ⟨i,j⟩ d) :=
    sum_congr rfl fun j _ => sum_congr rfl fun d _ => (leaf_rules ha b ⟨i,j⟩ d).2
  change Block.splits s + (hubCost _ (mask e) +
    ((Bill.totals s (mask e)).map partialFlag).sum) = _
  rw [hs, show hubCost (arms i.2) (mask e) = _ from (hub_rules ha b i).2,
    zipMask,List.map_ofFn,List.sum_ofFn]
  exact congrArg (fun z => _ + (junctions π a b i + z))
    (sum_congr rfl fun j _ => (node_rules ha b ⟨i,j⟩).2)

theorem charge_eq (ha : Board.Even (shape π) a) :
    Bill.charge (labeling ha) = Board.mixed (shape π) a := by
  have side (b : Bool) : mixed ((labeling ha).bank b) ((labeling ha).mask b) =
      ∑ v, mixedAt π a (b,v) := by
    have eq : (∑ i, junctions π a b i) = ∑ u, mixedAt π a (hub b u) := by
      simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,junctions]
    change (∑ i, Block.mixed (socketBits π a b i) (mask (branchBits a b i))) = _
    simp_rw [block_eq ha]
    rw [sum_add_distrib,sum_add_distrib,eq,Fintype.sum_sum_type,Fintype.sum_sum_type]
    conv_rhs => rw [Fintype.sum_prod_type,Fintype.sum_sigma,Fintype.sum_sigma]
    rw [add_comm (∑ u, mixedAt π a (hub b u))]
    rfl
  change _ = ∑ v, mixedAt π a v
  rw [Bill.charge,side,side,Fintype.sum_prod_type,Fintype.sum_bool]

theorem good (hπ : Good π) : Board.Good (shape π) := by
  intro a ha
  let w := labeling ha
  have r := hπ _ _ w.valid (w.mask true) (w.mask false)
  dsimp only at r ⊢
  have ports : (∑ u, (a (.inr u)).toNat) = ∑ u, (Bill.read w u).toNat :=
    sum_congr rfl fun u _ => congrArg Bool.toNat (node_rules ha u.1 u.2).1.symm
  rw [ports,Bill.read_count,Bill.port_card,← charge_eq ha]
  exact r
end Dense.Tree
