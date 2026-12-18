module
public import TSP.Parity.Base
@[expose] public section
noncomputable section
open Finset
namespace Star
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

def term (x v b : ℝ) (s : Bits) : ℝ :=
  x^(ones s) * v^(pos s) * (b/v)^(split s) * b^(opp s)
def W (x v b : ℝ) := ∑ s : Bits, term x v b s

def poly (x : ℝ) : List ℕ → ℝ
  | [] => 0
  | a :: l => a + x * poly x l

def coefs (d : ℕ) (i c : Bits → ℕ) : List ℕ :=
  (List.range (d+1)).map (fun j => ∑ s : Bits, if j = i s then c s else 0)

private theorem peval (x : ℝ) (l : List ℕ) (a : ℕ → ℕ) :
    poly x (l.map a) = ∑ i ∈ Finset.range l.length, (a (l[i]?.getD 0) : ℝ) * x^i := by
  induction l with
  | nil => simp [poly]
  | cons u l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, poly, ih, Finset.mul_sum]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem collect (x : ℝ) (d : ℕ) (i c : Bits → ℕ) (h : ∀ s, i s ≤ d) :
    poly x (coefs d i c) = ∑ s, (c s : ℝ)*x^(i s) := by
  rw [coefs, peval, List.length_range]
  have get (j : ℕ) (hj : j ∈ range (d+1)) :
      ((List.range (d+1))[j]?).getD 0 = j := by
    have ht : j < (List.range (d+1)).length := by simpa using hj
    simp [List.getElem?_eq_getElem ht]
  simp_rw [Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (i s)]
  · simp [get _ (mem_range.mpr (Nat.lt_succ_of_le (h s)))]
  · intro j hj ne; simp [get j hj, ne]
  · simp [Nat.lt_succ_of_le (h s)]

def lowI (s : Bits) := ones s + 4*split s - 4*pos s
def lowC (s : Bits) := 4^(2+pos s-split s)
def highI (s : Bits) := ones s + 3 - 6*(pos s+opp s)
def highC (s : Bits) := 32^(3-split s-opp s)

def lowP : List ℕ := [16, 0, 0, 48, 0, 100, 84, 144, 216, 180, 243, 189, 108, 81, 27]
theorem lowCoeffs : coefs 14 lowI lowC = lowP := by decide +kernel
theorem lowRange : ∀ s, lowI s ≤ 14 := by decide +kernel

def highP : List ℕ := [3099, 657, 1521, 37595, 19296, 19296, 34496, 864]
theorem highCoeffs : coefs 7 highI highC = highP := by decide +kernel
theorem highRange : ∀ s, highI s ≤ 7 := by decide +kernel
