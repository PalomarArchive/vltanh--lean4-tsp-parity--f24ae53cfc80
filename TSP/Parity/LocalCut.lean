module
public import TSP.Parity.Piece

@[expose] public section
noncomputable section
namespace Fixture.Box
open Finset
variable {I : Type} [Fintype I] {c e : ℕ} {G : Box I c e}
  {f : Fin e → ℕ} {p : I → ℕ}

theorem cut (h : G.Exit f p) (z : Fin c → Bool) {u} (a : z u = true) :
    2*(∑ i, if z (G.link i).1 && z (G.link i).2 then f i else 0) <
    ∑ v, G.degree f p v * (z v).toNat := by
  rw [G.total,charge,mul_sum]
  let x i := 2 * (if z (G.link i).1 && z (G.link i).2 then f i else 0)
  let y i := f i * ((z (G.link i).1).toNat + (z (G.link i).2).toNat)
  let t i := p i * (z (G.port i)).toNat
  have le (i) (_ : i ∈ univ) : x i ≤ y i := by
    unfold x y
    cases z (G.link i).1 <;> cases z (G.link i).2 <;> simp; omega
  change (∑ i, x i) < (∑ i, y i) + ∑ i, t i
  by_contra! n
  have r := sum_le_sum le
  have eq : (∑ i, x i) = ∑ i, y i := by omega
  have b : (∑ i, t i) = 0 := by omega
  have fixed : G.Fixed f z := by
    intro i fi
    have s := (sum_eq_sum_iff_of_le le).mp eq i (mem_univ _)
    unfold x y at s
    cases a : z (G.link i).1 <;> cases b : z (G.link i).2 <;> simp [a,b] at s ⊢ <;> omega
  have ext (i) (hi : 0 < p i) : z (G.port i) = false := by
    have s := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=t) (fun _ _ => Nat.zero_le _)).mp b i (mem_univ _)
    simpa [t,hi.ne'] using s
  exact Ne.symm Bool.false_ne_true (a.symm.trans (h z fixed ext u))
end Fixture.Box
