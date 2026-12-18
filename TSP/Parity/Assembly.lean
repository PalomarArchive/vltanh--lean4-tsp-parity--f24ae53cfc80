module
public import TSP.Parity.PartCount
public import TSP.Parity.Sockets
public import TSP.Parity.LocalRow
public import TSP.Parity.CubicCheck

@[expose] public section
noncomputable section
namespace Fixture
open Finset Board Journey
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
variable {V E P L : Type} {n m k c r s e u h : ℕ} {G : Shape V E P}
  {T : Signed G k} {F : Star.Formula m n k}

abbrev City (n m c r s : ℕ) (V L : Type) :=
  (Fin n × V × Fin c) ⊕ (Fin m × Fin r) ⊕ (L × Fin s)
abbrev Road (n m e u h : ℕ) (V E P L : Type) :=
  Rails n E P ⊕ Fin m ⊕ (Fin n × V × Fin e) ⊕ (Fin m × Fin u) ⊕ (L × Fin h)

def check (x : Fin n) (v : V) (j : Fin c) : City n m c r s V L := .inl (x,v,j)
def row (i : Fin m) (j : Fin r) : City n m c r s V L := .inr (.inl (i,j))
def stem (l : L) (j : Fin s) : City n m c r s V L := .inr (.inr (l,j))
def rail (x : Fin n) (a : E ⊕ P) : Road n m e u h V E P L := .inl (x,a)
def endLink (i : Fin m) : Road n m e u h V E P L := .inr (.inl i)
def checkLink (x : Fin n) (v : V) (j : Fin e) : Road n m e u h V E P L := .inr (.inr (.inl (x,v,j)))
def rowLink (i : Fin m) (j : Fin u) : Road n m e u h V E P L := .inr (.inr (.inr (.inl (i,j))))
def stemLink (l : L) (j : Fin h) : Road n m e u h V E P L := .inr (.inr (.inr (.inr (l,j))))

structure Wiring (T : Signed G k) (F : Star.Formula m n k) (L : Type) where
  pin : Sockets T
  dup : (L × Bool) ≃ Fin m

namespace Wiring
variable (w : Wiring T F L) (C : Check c e) (R : Row r u) (S : Stem s h)

def contact (x : Fin n) (i : Pin E P) : City n m c r s V L :=
  check x (w.pin.atPin i).1 (C.port (w.pin.atPin i).2)
def literal (p : P) (x : Fin n) := F.symm (x,T.slots.symm p)
def slot (i : Fin m × Star.I) : Rails n E P := ((F i).1,.inr (T.slots (F i).2))

def link : Road n m e u h V E P L → City n m c r s V L × City n m c r s V L
  | .inl (x,.inl i) => (w.contact C x (.inl (i,true)),w.contact C x (.inl (i,false)))
  | .inl (x,.inr p) =>
    let a := literal (F:=F) (T:=T) p x
    (w.contact C x (.inr p),row a.1 (R.port (some a.2)))
  | .inr (.inl i) =>
    (row i (R.port none),stem (w.dup.symm i).1 (S.port (w.dup.symm i).2))
  | .inr (.inr (.inl (x,v,j))) => (check x v (C.link j).1,check x v (C.link j).2)
  | .inr (.inr (.inr (.inl (i,j)))) => (row i (R.link j).1,row i (R.link j).2)
  | .inr (.inr (.inr (.inr (l,j)))) => (stem l (S.link j).1,stem l (S.link j).2)

def graph : Net (City n m c r s V L) (Road n m e u h V E P L) :=
  ⟨fun j => (w.link C R S j).1,fun j => (w.link C R S j).2,fun _ => 1,fun _ => Nat.zero_lt_one⟩

variable (f : Road n m e u h V E P L → ℕ)
def cp (x : Fin n) (v : V) (b : Bool × Bool) := f (rail x (w.pin.wire v b.1 b.2))
def rp (T : Signed G k) (F : Star.Formula m n k) (f : Road n m e u h V E P L → ℕ)
    (i : Fin m) : Option Star.I → ℕ
  | none => f (endLink i)
  | some j => f (.inl (slot (T:=T) (F:=F) (i,j)))
def sp (l : L) (b : Bool) := f (endLink (w.dup (l,b)))
end Wiring
end Fixture
