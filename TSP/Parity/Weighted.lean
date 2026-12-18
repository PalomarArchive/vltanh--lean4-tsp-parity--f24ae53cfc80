module
public import TSP.Parity.BoardMetric

@[expose] public section
noncomputable section
namespace Weighted
open Journey Finset
set_option maxHeartbeats 1000000
variable {X : Type} {N L : ℕ} (e : X ≃ Fin N) {d : X → X → ℕ}

def offset (x y : X) : ℕ := ((e x).val - (e y).val) + ((e y).val - (e x).val)

theorem zero (x y : X) : offset e x y = 0 ↔ x = y := by
  unfold offset
  exact ⟨fun h => e.injective (Fin.ext (by omega)),by rintro rfl; simp⟩

theorem sym (x y : X) : offset e x y = offset e y x := Nat.add_comm _ _
theorem small (x y : X) : offset e x y ≤ N := by unfold offset; omega
theorem triangle (x y z : X) : offset e x z ≤ offset e x y + offset e y z := by
  unfold offset; omega

/-- Positions in a row form a unit path. The link from (a,b) to (b,a)
has length L times the original distance plus 2N. -/
def distance [DecidableEq X] (L : ℕ) (d : X → X → ℕ) (a b : X × X) : ℕ :=
  L*d a.1 b.1 + if a.1 = b.1 then offset e a.2 b.2
    else 2*N + offset e a.2 b.1 + offset e b.2 a.1

def Adj (a b : X × X) : Prop :=
  (a.1 = b.1 ∧ offset e a.2 b.2 = 1) ∨ (a.1 ≠ b.1 ∧ a.2 = b.1 ∧ b.2 = a.1)

def Realizes {Y : Type} (A : Y → Y → Prop) (D : Y → Y → ℕ) : Prop :=
  Metric D ∧ (∀ x, ¬A x x) ∧ (∀ x y, A x y → A y x) ∧
    (∀ x, ∃ S : Finset Y, S.card ≤ 3 ∧ ∀ y, A x y → y ∈ S) ∧
    ∀ x y, x ≠ y → ∃ z, A x z ∧ D x y = D x z + D z y

variable [DecidableEq X]

theorem metric (hd : Metric d) : Metric (distance e L d) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩
    have pos := (e x).isLt
    by_cases h : x = y
    · subst y; simp [distance,(hd.1 x x).mpr rfl,zero]
    simp [distance,h,show 2*N ≠ 0 by omega]
  · intro x y
    unfold distance
    rw [hd.2.1 x.1 y.1, sym e x.2 y.2]
    simp only [@eq_comm X y.1 x.1]; split <;> omega
  · rintro ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩
    apply (show ∀ a b c u v w : ℕ, a ≤ b + c → u ≤ v + w →
      a + u ≤ b + v + (c + w) by intros; omega) _ _ _ _ _ _ (by rw [← mul_add]; exact Nat.mul_le_mul_left L (hd.2.2 x y z))
    simp only
    by_cases a : x = y
    · subst y
      by_cases b : x = z
      · subst z; simpa using triangle e i j k
      simp only [b, ↓reduceIte]
      have := triangle e i j z
      omega
    by_cases b : y = z
    · subst z; simp only [a, ↓reduceIte]
      have := triangle e k j x
      rw [sym e k j] at this
      omega
    split_ifs <;> have := small e i z <;> have := small e k x <;> have := small e i k <;> omega

theorem degree (x : X × X) : ∃ S : Finset (X × X), S.card ≤ 3 ∧ ∀ y, Adj e x y → y ∈ S := by
  let i := (e x.2).val
  let prev : Fin N := ⟨i-1,by unfold i; omega⟩
  let next : Fin N := ⟨min (i+1) (N-1),by unfold i; omega⟩
  refine ⟨{(x.1,e.symm prev),(x.1,e.symm next),(x.2,x.1)},?_,?_⟩
  · exact card_le_three
  rintro ⟨a,b⟩ (⟨rfl,h⟩|⟨_,rfl,rfl⟩)
  · simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    simp only [offset] at h
    by_cases u : (e b).val < i
    · exact .inl ⟨trivial, (e.eq_symm_apply).mpr (Fin.ext (by simp only [prev]; unfold i at *; omega))⟩
    exact .inr (.inl ⟨trivial,(e.eq_symm_apply).mpr (Fin.ext (by simp only [next]; unfold i at *; omega))⟩)
  simp

omit [DecidableEq X] in
theorem step {x y : X} (ne : x ≠ y) :
    ∃ z, offset e x z = 1 ∧ offset e x y = 1 + offset e z y := by
  have h : (e x).val ≠ (e y).val := fun h => ne (e.injective (Fin.ext h))
  by_cases lt : (e x).val < (e y).val
  · refine ⟨e.symm ⟨(e x).val+1,by omega⟩,?_⟩
    simp only [offset,Equiv.apply_symm_apply]; omega
  refine ⟨e.symm ⟨(e x).val-1,by omega⟩,?_⟩
  simp only [offset,Equiv.apply_symm_apply]; omega

theorem realizes (hd : Metric d) : Realizes (Adj e) (distance e L d) := by
  refine ⟨metric e hd,fun a => ?_,?_,degree e,?_⟩
  · simp [Adj,offset]
  · rintro a b (⟨eq,h⟩|⟨u,v,w⟩)
    · exact .inl ⟨eq.symm, (sym _ _ _).trans h⟩
    exact .inr ⟨Ne.symm u,w,v⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have r (x : X) := (hd.1 x x).mpr rfl
  by_cases a : x = y
  · subst y
    obtain ⟨z,b,c⟩ := step e (show i ≠ j from fun eq => h (by rw [eq]))
    exact ⟨(x,z),.inl ⟨rfl,b⟩,by simp [distance,r,b,c]⟩
  by_cases b : i = y
  · subst i
    refine ⟨(y,x),.inr ⟨a,rfl,rfl⟩,?_⟩
    simp [distance,a,r,(zero e x x).mpr rfl,sym e j x,add_assoc]
  obtain ⟨z,b,c⟩ := step e b
  refine ⟨(x,z),.inl ⟨rfl,b⟩,?_⟩
  simp [distance,a,r,b,c]; omega
end Weighted
