module
public import TSP.Parity.StarBoard

@[expose] public section
noncomputable section
namespace Board
open Finset
set_option maxHeartbeats 1400000
variable {V E P : Type} {k n : ℕ} {G : Shape V E P}
abbrev Pin (E P : Type) := (E × Bool) ⊕ P

def line : Pin E P → E ⊕ P
  | .inl (i,_) => .inl i
  | .inr p => .inr p

def owner (G : Shape V E P) : Pin E P → V
  | .inl (i,b) => if b then G.left i else G.right i
  | .inr p => G.port p

structure Sockets (T : Signed G k) where
  atPin : Pin E P ≃ (V × Bool × Bool)
  vertex : ∀ i, (atPin i).1 = owner G i
  sign : ∀ i, (atPin i).2.1 = T.sign (line i)

variable [Fintype V] [Fintype E] [Fintype P]
theorem pin_sum (t : Tally G) (f : E ⊕ P → ℕ) (z : V → ℕ) :
    (∑ i : Pin E P, f (line i) * z (owner G i)) = ∑ v, G.load f v * z v := by
  rw [t]
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,line,owner,mul_add,sum_add_distrib]

theorem sockets (t : Tally G) (T : Signed G k) : Nonempty (Sockets T) := by
  classical
  let dest (i : Pin E P) := (owner G i,T.sign (line i))
  have count (a : V × Bool) : Fintype.card {i // dest i = a} = 2 := by
    rcases a with ⟨v,b⟩
    let f (e : E ⊕ P) := (T.sign e == b).toNat
    let z (u : V) := if u = v then 1 else 0
    have h := pin_sum t f z
    have r (i : Pin E P) : f (line i)*z (owner G i) = if dest i = (v,b) then 1 else 0 := by
      by_cases a : owner G i = v <;> simp [z,f,dest,a,Bool.toNat]
    simp_rw [r] at h
    rw [Fintype.card_subtype]
    simpa [z, mul_ite, show G.load f v = 2 from T.balanced b v] using h
  let e (a : V × Bool) : {i // dest i = a} ≃ Bool :=
    Fintype.equivOfCardEq (by rw [count,Fintype.card_bool])
  let f (i : Pin E P) : V × Bool × Bool :=
    (owner G i,T.sign (line i),e (dest i) ⟨i,rfl⟩)
  have surj : Function.Surjective f := by
    rintro ⟨v,b,c⟩
    obtain ⟨⟨i,h⟩,rfl⟩ := (e (v,b)).surjective c
    refine ⟨i,?_⟩
    have eq (w : V × Bool) (hw : dest i = w) : f i = (w.1,w.2,e w ⟨i,hw⟩) := by
      subst w; rfl
    exact eq _ h
  have inj : Function.Injective f := by
    intro i j h
    have eq : dest i = dest j := congrArg (fun u => (u.1,u.2.1)) h
    have t (x y : V × Bool) (p : {i // dest i = x}) (q : {i // dest i = y})
        (a : x = y) (b : e x p = e y q) : p.val = q.val := by
      subst y
      exact congrArg Subtype.val ((e _).injective b)
    exact t _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ eq (congrArg (fun u => u.2.2) h)
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,fun _ => rfl,fun _ => rfl⟩

namespace Sockets
variable {T : Signed G k} (s : Sockets T)
def wire (v : V) (b j : Bool) := line (s.atPin.symm (v,b,j))

omit [Fintype V] [Fintype E] [Fintype P] in
theorem polarity (v : V) (b j : Bool) : T.sign (s.wire v b j) = b := by
  rw [wire,← s.sign,Equiv.apply_symm_apply]

theorem load (t : Tally G) (f : E ⊕ P → ℕ) (v : V) :
    G.load f v = ∑ b, ∑ j, f (s.wire v b j) := by
  classical
  have h := pin_sum t f (fun u => if u = v then 1 else 0)
  rw [← Equiv.sum_comp s.atPin.symm] at h
  simp_rw [← s.vertex,Equiv.apply_symm_apply] at h
  simpa [Fintype.sum_prod_type,wire,mul_ite,sum_add_distrib] using h.symm

omit [Fintype V] [Fintype E] [Fintype P] in
theorem selected (a : Fin n → Bool) (x : Fin n) (v : V) (b j : Bool) :
    (T.sign (s.wire v b j) == a x) = (b == a x) := by rw [s.polarity]

theorem count (t : Tally G) (r : Rails n E P → ℕ) (x : Fin n) (v : V) (b : Bool) :
    cnt T r x v b = ∑ j, r (x,s.wire v b j) % 2 := by
  rw [cnt,s.load t]
  simp [s.polarity]
end Sockets
end Board
