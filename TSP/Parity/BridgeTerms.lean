module
public import TSP.Parity.BridgePoly

@[expose] public section
noncomputable section
namespace TSP.Mix.Bridge
open TSP.Hom TSP.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def n₀ (r : Row) := r.k-r.i+2
def n₁ (r : Row) := 3-remove r
def oddSplit (r : Row) := r.k-r.i+1-remove r
def evenP (r : Row) := tr r (plus (mono (n₀ r) 0 (r.c*r.a))
    (mono (n₀ r) (n₀ r) (3*r.num)))
def oddP (r : Row) := tr r (plus (mono (n₁ r) (n₁ r) (r.c*r.a))
    (mono (n₁ r) (oddSplit r) (3*r.num)))
def room (h : ℕ) (r : Row) (a : Profile) := 10*h - n₀ r*(2*h-a.1) - n₁ r*a.1
def exponent (h : ℕ) (r : Row) (a : Profile) (d : MD) :=
  shift h r + remove r*a.1 + r.k*d.1 - r.i*d.1 - r.k*d.2
def opt (h : ℕ) (r : Row) (a : Profile) (d : MD) :=
  tr r (mono (room h r a) (exponent h r a d)
    (r.num^d.1 * r.c^(nodes h-d.1) * r.a^(nodes h+d.2-d.1)))
def bestP (h : ℕ) (r : Row) (a : Profile) (l : List MD) :=
  l.foldr (fun d prev => List.zipWith Nat.max (opt h r a d) prev)
    (List.replicate (room h r a+1) 0)

/-- These identities ensure that the powers fit their prescribed degrees
    and that each natural subtraction and division has its intended value. -/
abbrev Fits (h : ℕ) (r : Row) (a : Profile) (d : MD) :=
  exponent h r a d ≤ room h r a ∧
  exponent h r a d + r.i*d.1 + r.k*d.2 = shift h r + remove r*a.1 + r.k*d.1 ∧
  nodes h-d.1+d.1 = nodes h ∧ nodes h+d.2-d.1+d.1 = nodes h+d.2

abbrev FitsRow (h : ℕ) (r : Row) :=
  0 < r.a ∧ 0 < r.c ∧ 0 < r.num ∧ 0 < r.hi ∧
  n₀ r + r.i = r.k + 2 ∧ n₁ r + remove r = 3 ∧
  oddSplit r + remove r + r.i = r.k + 1 ∧ oddSplit r ≤ n₁ r ∧
  shift h r-r.i*(h/2)+r.i*(h/2) = shift h r ∧
  (r.c*r.a)^(2*h+nodes h) / r.c^(h/2) * r.c^(h/2) = (r.c*r.a)^(2*h+nodes h)

abbrev FitsProfile (h : ℕ) (r : Row) (a : Profile) :=
  2*h-a.1+a.1 = 2*h ∧
  n₀ r*(2*h-a.1) + n₁ r*a.1 + room h r a = 10*h ∧
  ∀ d ∈ a.2.2, Fits h r a d

variable {h : ℕ} {r : Row} {u v : ℝ} {a : Profile} {d : MD}

theorem degrees (hr : r = first ∨ r = middle ∨ r = penultimate ∨ r = endpoint)
    (hh : h = 4 ∨ h = 6) :
    FitsRow h r ∧ ∀ a ∈ Barrier.profiles h, FitsProfile h r a := by
  rcases hr with rfl|rfl|rfl|rfl <;> rcases hh with rfl|rfl <;> decide +kernel

def port (r : Row) (x : ℝ) := (r.a:ℝ)/x^r.k
def split (r : Row) (x : ℝ) := (r.num:ℝ)/(r.c*x^r.i) / port r x
def charge (h : ℕ) (r : Row) (x : ℝ) :=
  (r.c*r.a:ℝ)^(2*h+nodes h) * x^(shift h r)
def cost (h : ℕ) (r : Row) (a : Profile) (x : ℝ) :=
  (r.c*r.a:ℝ)^(nodes h) * x^(shift h r+remove r*a.1)

theorem at_even (g : FitsRow h r) (hd : (r.den:ℝ)*(u+v)=1)
    (hx : 0 < point r u v) :
    value u v (evenP r) = (r.c*r.a:ℝ) * (1+3*(point r u v)^2*split r (point r u v)) := by
  obtain ⟨ha,hc,_,_,i,_⟩ := g
  rw [evenP,transformed _ hd,value_plus _ _ _ _ (by rw [len_mono _ (Nat.zero_le _),
    len_mono _ (le_refl _)]),at_mono,at_mono]
  have e := congrArg (fun k => (point r u v)^k) i
  simp only [pow_add] at e
  unfold split port
  push_cast
  field_simp
  linarith only [congrArg (fun t => 3*(r.num:ℝ)*t) e]

theorem at_odd (g : FitsRow h r) (hd : (r.den:ℝ)*(u+v)=1)
    (hx : 0 < point r u v) :
    value u v (oddP r) * (point r u v)^(remove r) =
      (r.c*r.a:ℝ) * ((point r u v)^3+3*(point r u v)*split r (point r u v)) := by
  obtain ⟨ha,hc,_,_,_,i,j,k,_⟩ := g
  rw [oddP,transformed _ hd,value_plus _ _ _ _ (by rw [len_mono _ k,
    len_mono _ (le_refl _)]),at_mono,at_mono]
  have e := congrArg (fun k => (point r u v)^k) i
  have f := congrArg (fun k => (point r u v)^k) j
  simp only [pow_add,pow_one] at e f
  unfold split port
  push_cast
  rw [add_mul,mul_assoc _ ((point r u v)^n₁ r),e]
  field_simp
  ring_nf
  linarith only [congrArg (fun t => 3*(r.num:ℝ)*t) f]

theorem at_opt (g : FitsRow h r) (hd : (r.den:ℝ)*(u+v)=1)
    (hx : 0 < point r u v) (j : Fits h r a d) :
    value u v (opt h r a d) = cost h r a (point r u v) *
      (split r (point r u v)^d.1 * port r (point r u v)^d.2) := by
  obtain ⟨ha,hc,_⟩ := g
  obtain ⟨_,i,j,k⟩ := j
  rw [opt,transformed _ hd,at_mono]
  have ex := congrArg (fun i => (point r u v)^i) i
  have ec := congrArg (fun i => (r.c:ℝ)^i) j
  have ea := congrArg (fun i => (r.a:ℝ)^i) k
  simp only [pow_add,pow_mul] at ex ec ea
  unfold split port cost
  push_cast
  simp only [div_pow,mul_pow,pow_add,pow_mul]
  field_simp
  have e := congrArg (fun t => (r.num:ℝ)^d.1*t) (congrArg₂ (· * ·) ex (congrArg₂ (· * ·) ec ea))
  linarith only [e]

theorem at_base (g : FitsRow h r) (hd : (r.den:ℝ)*(u+v)=1)
    (hx : 0 < point r u v) :
    value u v (base h r) = charge h r (point r u v) *
      ((1+(point r u v)^2)^(3*h)*(split r (point r u v)*port r (point r u v))^(h/2)) := by
  obtain ⟨ha,hc,_,_,_,_,_,_,i,j⟩ := g
  rw [base,transformed _ hd,value_mul,at_mono,at_binomial]
  have ex := congrArg (fun k => (point r u v)^k) i
  have ec := congrArg (Nat.cast (R:=ℝ)) j
  simp only [pow_add,pow_mul] at ex
  simp only [Nat.cast_mul,Nat.cast_pow] at ec
  unfold split charge
  rw [div_mul_cancel₀ _ (by unfold port; positivity)]
  simp only [div_pow,mul_pow,Nat.cast_pow,Nat.cast_mul,pow_mul]
  field_simp
  simp only [mul_pow] at ec
  have e := congrArg₂ (· * ·) ex ec
  linarith only [e]

end TSP.Mix.Bridge
