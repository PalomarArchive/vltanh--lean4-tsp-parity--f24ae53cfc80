module

public import TSP.Block

@[expose] public section

/-! A compressed upper bound on the weighted count of distinct boundary strings.
    Each profile gives the number of odd leaves, multiplicity, and Pareto list
    of (mixed upper vertices, selected ports). See scripts/compressed.py. -/
namespace TSP.Mix
open TSP.Hom TSP.Block

abbrev Profile := Nat × Nat × List (Nat × Nat)

def shapes4 : List Profile := [
  (0, 1, [(0, 0)]),
  (1, 8, [(1, 1)]),
  (2, 4, [(1, 0), (2, 2), (3, 4)]),
  (2, 24, [(2, 2)]),
  (3, 24, [(2, 1), (3, 3)]),
  (4, 6, [(1, 2), (2, 4)]),
  (3, 32, [(3, 3)]),
  (4, 48, [(3, 2), (4, 4)]),
  (5, 24, [(2, 3)]),
  (6, 4, [(1, 4)]),
  (4, 16, [(4, 4)]),
  (5, 32, [(3, 1), (4, 3)]),
  (6, 24, [(2, 2), (3, 4)]),
  (7, 8, [(1, 3)]),
  (8, 1, [(0, 4)])]

def shapes6 : List Profile := [
  (0, 1, [(0, 0)]),
  (1, 12, [(1, 1)]),
  (2, 6, [(1, 0), (2, 2), (5, 6)]),
  (2, 60, [(2, 2)]),
  (3, 60, [(2, 1), (3, 3)]),
  (4, 6, [(1, 2), (4, 6)]),
  (3, 160, [(3, 3)]),
  (4, 24, [(3, 2), (6, 6)]),
  (5, 48, [(2, 3)]),
  (6, 20, [(2, 4), (3, 6)]),
  (4, 216, [(3, 2), (4, 4)]),
  (4, 240, [(4, 4)]),
  (5, 144, [(4, 3)]),
  (6, 144, [(3, 4)]),
  (7, 48, [(2, 3), (3, 5)]),
  (4, 9, [(2, 2), (3, 4), (4, 6)]),
  (5, 72, [(3, 3), (4, 5)]),
  (5, 336, [(4, 3), (5, 5)]),
  (6, 72, [(3, 2), (4, 4), (5, 6)]),
  (8, 6, [(1, 4), (2, 6)]),
  (5, 192, [(5, 5)]),
  (6, 288, [(5, 4)]),
  (7, 192, [(4, 5)]),
  (8, 96, [(3, 4), (4, 6)]),
  (6, 144, [(4, 4)]),
  (7, 72, [(3, 5)]),
  (6, 192, [(5, 4), (6, 6)]),
  (7, 288, [(4, 3), (5, 5)]),
  (8, 144, [(3, 4)]),
  (9, 60, [(2, 5)]),
  (8, 9, [(2, 6)]),
  (10, 6, [(1, 6)]),
  (6, 64, [(6, 6)]),
  (7, 192, [(5, 1), (6, 5)]),
  (8, 96, [(4, 2), (5, 6)]),
  (9, 160, [(3, 3), (4, 5)]),
  (8, 144, [(4, 2), (5, 4), (6, 6)]),
  (10, 24, [(2, 4), (3, 6)]),
  (10, 36, [(2, 4)]),
  (11, 12, [(1, 5)]),
  (12, 1, [(0, 6)])]

structure Row where
  lo : Nat
  hi : Nat
  den : Nat
  c : Nat
  i : Nat
  a : Nat
  k : Nat
  num : Nat

def first : Row := ⟨0,9,20,1,0,5,2,1⟩
def middle : Row := ⟨9,12,20,6,2,2,3,1⟩
def last : Row := ⟨3,5,5,15,4,1,4,1⟩

def tr (r : Row) (p : Poly) := change r.den r.den r.lo r.hi p
def powP (p : Poly) (n : Nat) := Nat.rec (motive := fun _ => Poly) [1] (fun _ q => mul p q) n

def nodes (h : Nat) := h + (if h = 4 then 1 else 2)
def shift (h : Nat) (r : Row) := if r.lo = 0 then 0 else r.k*h
def remove (r : Row) := if r.lo = 0 then 3 else 0

def upper (h : Nat) (r : Row) (f : Profile) : Poly :=
  let u := f.1
  let cut := remove r
  let n0 := r.k-r.i+2
  let n1 := 3-cut
  let n := 10*h - n0*(2*h-u) - n1*u
  let z := r.c*r.a
  let even := tr r (plus (mono n0 0 z) (mono n0 n0 (3*r.num)))
  let odd := tr r (plus (mono n1 n1 z) (mono n1 (r.k-r.i+1-cut) (3*r.num)))
  let option (md : Nat × Nat) :=
    let m := md.1
    let d := md.2
    let e := shift h r + cut*u + r.k*m - r.i*m - r.k*d
    let c := r.num^m*r.c^(nodes h-m)*r.a^(nodes h+d-m)
    tr r (mono n e c)
  let best := f.2.2.foldr (fun md prev => List.zipWith Nat.max (option md) prev)
    (List.replicate (n+1) 0)
  scale f.2.1 (mul (mul (powP even (2*h-u)) (powP odd u)) best)

def top (h : Nat) (r : Row) : Poly :=
  (if h = 4 then shapes4 else shapes6).foldr
    (fun f p => plus (upper h r f) p) (List.replicate (10*h+1) 0)

def base (h : Nat) (r : Row) : Poly :=
  let e := shift h r - r.i*(h/2)
  let c := r.num^(h/2)*((r.c*r.a)^(2*h+nodes h)/r.c^(h/2))
  tr r (mul (mono (4*h) e c) (binomial (3*h)))

def rate (r : Row) (x y : Nat) : Prop :=
  ∀ n : Nat, 0 < n →
    (ev x y (top 4 r) ^ 7 * ev x y (top 6 r) ^ 2)^n <
    (ev x y (base 4 r) ^ 7 * ev x y (base 6 r) ^ 2)^n

set_option maxHeartbeats 80000000
set_option maxRecDepth 32000

private theorem ev_mul (x y : Nat) (p q : Poly) :
    ev x y (mul p q) = ev x y p * ev x y q := by
  cases q with
  | nil => simp [mul, ev]
  | cons a q => exact ev_times x y a q p

private theorem hi₄ (x y : Nat) (hy : 0 < y) :
    10000 * ev x y (top 4 last) < 10535 * ev x y (base 4 last) := by
  rw [← ev_scale, ← ev_scale]
  exact (strict x y hy _ _ (by decide +kernel)).2

private theorem hi₄₆ (x y : Nat) (hy : 0 < y) :
    10000 * (ev x y (top 4 last) * ev x y (top 6 last)) <
    8775 * (ev x y (base 4 last) * ev x y (base 6 last)) := by
  rw [← ev_mul, ← ev_mul, ← ev_scale, ← ev_scale]
  exact (strict x y hy _ _ (by decide +kernel)).2

private theorem both (r : Row) (x y : Nat) (hy : 0 < y)
    (ok : below (top 4 r) (base 4 r) && below (top 6 r) (base 6 r)) :
    rate r x y := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨h, k⟩ := ok
  have a := (strict x y hy _ _ h).2
  have b := (strict x y hy _ _ k).2
  intro n hn
  exact Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_lt_of_lt
    (Nat.pow_lt_pow_left a (by decide)) (Nat.pow_lt_pow_left b (by decide))) (Nat.ne_of_gt hn)

private theorem combine (a b c d : Nat)
    (h : 10000*a < 10535*c) (k : 10000*(a*b) < 8775*(c*d)) :
    a^7*b^2 < c^7*d^2 := by
  have t := Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left h (show 5 ≠ 0 by decide))
    (Nat.pow_lt_pow_left k (show 2 ≠ 0 by decide))
  have e (i j x y : Nat) :
      (i*x)^5*(j*(x*y))^2 = (i^5*j^2)*(x^7*y^2) := by
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, show x^7 = x^5*x^2 from Nat.pow_add x 5 2]
    ac_rfl
  rw [e, e] at t
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le t
    (Nat.mul_le_mul_right _ (show 10535^5*8775^2 ≤ 10000^5*10000^2 by decide)))

/-- The seven-to-two mixture is strictly subcritical at every rational point
    of all three intervals, for every positive repetition count. -/
theorem compressedDecay (x y : Nat) (hy : 0 < y) :
    rate first x y ∧ rate middle x y ∧ rate last x y := by
  refine ⟨both first x y hy (by decide +kernel), both middle x y hy (by decide +kernel), ?_⟩
  intro n hn
  exact Nat.pow_lt_pow_left (combine _ _ _ _ (hi₄ x y hy) (hi₄₆ x y hy)) (Nat.ne_of_gt hn)

end TSP.Mix
