module
public import TSP.Parity.AssemblyDegree

@[expose] public section
noncomputable section
namespace Fixture
open Finset Journey UnitNet
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
variable {V E P L : Type} {n m k c r s e u h : ℕ} {G : Board.Shape V E P}
  {T : Board.Signed G k} {F : Star.Formula m n k}

def bits (F : Star.Formula m n k) (a : Fin n → Bool) (i : Fin m) : Star.Triple :=
  fun j => Star.lit F a (i,j)

def Ends (R : Row r u) (t : Star.Triple) (z : Fin r → Bool) :=
  Even ((z (R.port none)).toNat + ∑ j, (t j).toNat*(z (R.port (some j))).toNat) ∧
    ((∀ i, 0 < taps t 1 i → z (R.port i) = false) → ∀ j, z j = false)

theorem ends_zero (R : Row r u) (t : Star.Triple) {z : Fin r → Bool} (a : ∀ i, z i = false) :
    Ends R t z := by simp [Ends,a]

theorem ends_ok {R : Row r u} {t : Star.Triple} {g : Fin u → ℕ} {z : Fin r → Bool}
    (p : ∀ i, Even (R.degree g (taps t 1) i)) (a : R.Exit g (taps t 1)) (h : R.Fixed g z) :
    Ends R t z := by
  refine ⟨?_,a z h⟩
  simpa only [Fintype.sum_option,taps,one_mul] using R.even_piece g _ h p

def Stable {X D : Type} (N : Net X D) (f : D → ℕ) (z : X → Bool) :=
  ∀ i, 0 < f i → z (N.a i) = z (N.b i)

namespace Wiring
variable (w : Wiring T F L) (C : Check c e) (R : Row r u) (S : Stem s h)

def mates : Routing.Stems m where
  other i := w.dup ((w.dup.symm i).1,!(w.dup.symm i).2)
  inv := by intro i;simp
  ne := by intro i; obtain ⟨⟨l,b⟩,rfl⟩ := w.dup.surjective i;simp

def project (C : Check c e) (R : Row r u) (z : City n m c r s V L → Bool) :
    Routing.Part m n V :=
  ⟨fun i => z (row i (R.port none)), fun x v => z (check x v (C.port (true,true)))⟩

variable {C R S w} {z : City n m c r s V L → Bool}
  {f : Road n m e u h V E P L → ℕ} {a : Fin n → Bool}

structure Pattern (w : Wiring T F L) (C : Check c e) (R : Row r u)
    (a : Fin n → Bool) (z : City n m c r s V L → Bool) : Prop where
  uniform : ∀ x v j, z (check x v j) = (project C R z).check x v
  stems : ∀ l b j, z (row (w.dup (l,b)) (R.port none)) = z (stem l j)
  rows : ∀ i, Ends R (bits F a i) (fun j => z (row i j))

theorem contacts (p : Pattern w C R a z) (x : Fin n) (i : Board.Pin E P) :
    z (w.contact C x i) = (project C R z).check x (Board.owner G i) := by
  rw [contact,p.uniform,w.pin.vertex]

theorem projects (p : Pattern w C R a z) (stable : Stable (w.graph C R S) f z)
    (select : ∀ x i, T.sign i = a x → 0 < f (rail x i)) (ne : ∃ v, z v = true) :
    (project C R z).Valid w.mates T F a := by
  let q := project C R z
  have lit (i : Fin m) (j : Star.I) (h : bits F a i j = true) :
      q.check (F (i,j)).1 (G.port (T.slots (F (i,j)).2)) = z (row i (R.port (some j))) := by
    have e : T.sign (.inr (T.slots (F (i,j)).2)) = a (F (i,j)).1 := by
      rw [T.polarity];exact (of_decide_eq_true h).symm
    have eq := stable _ (select _ _ e)
    simpa only [graph,rail,link,literal,Prod.mk.eta,Equiv.symm_apply_apply,contacts p,
      Board.owner] using eq
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! vanish
    simp only [Bool.not_eq_true] at vanish
    obtain ⟨j,b⟩ := ne
    have y (i) : z (row i (R.port none)) = false := vanish.1 i
    have t : z j = false := by
      rcases j with ⟨x,v,j⟩|⟨i,j⟩|⟨l,j⟩
      · exact (p.uniform x v j).trans (vanish.2 x v)
      · refine (p.rows i).2 ?_ j
        rintro (_|j) h
        · exact y i
        have e : bits F a i j = true := by cases hh : bits F a i j <;> simp [taps,hh] at h ⊢
        exact (lit i j e).symm.trans (vanish.2 _ _)
      exact (p.stems l true j).symm.trans (y _)
    simp [t] at b
  · intro i
    obtain ⟨⟨l,b⟩,rfl⟩ := w.dup.surjective i
    simp only [project,mates,Equiv.symm_apply_apply]
    exact (p.stems l b (S.port b)).trans (p.stems l (!b) (S.port b)).symm
  · intro x i h
    have eq := stable _ (select x _ h)
    simpa only [graph,rail,link,contacts p,Board.owner,Bool.false_eq_true,↓reduceIte] using eq
  intro i
  have eq (j : Star.I) : (q.active T a (F (i,j))).toNat =
      (bits F a i j).toNat * (z (row i (R.port (some j)))).toNat := by
    have t : ((F (i,j)).2.1 == a (F (i,j)).1) = bits F a i j := by
      simp only [bits,Star.lit];cases (F (i,j)).2.1 <;> cases a (F (i,j)).1 <;> rfl
    rw [Routing.Part.active,t]
    cases h : bits F a i j
    · simp
    simp [lit i j h]
  change Even ((q.stem i).toNat + ∑ j, (q.active T a (F (i,j))).toNat)
  simp_rw [eq]
  exact (p.rows i).1
end Wiring
end Fixture
