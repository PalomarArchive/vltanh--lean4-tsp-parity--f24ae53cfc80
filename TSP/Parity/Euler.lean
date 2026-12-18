module
public import TSP.Parity.Base

@[expose] public section
noncomputable section
namespace Journey
open Finset
set_option maxHeartbeats 2000000
variable {X E : Type} [DecidableEq X] [DecidableEq E] [Fintype X] [Fintype E]

def spend (G : Net X E) (f : E → ℕ) := ∑ e, f e * G.w e
def ends (G : Net X E) (f : E → ℕ) (z : X → ℕ) :=
  ∑ e, f e * (z (G.a e) + z (G.b e))
def Euler (G : Net X E) (f : E → ℕ) :=
  (∀ z, ends G f z % 2 = 0) ∧
  ∀ z : X → Bool, (∀ e, 0 < f e → z (G.a e) = z (G.b e)) → ∀ x y, z x = z y

def unit (e : E) : E → ℕ := fun j => if j = e then 1 else 0

inductive Walk (G : Net X E) : X → X → (E → ℕ) → Finset X → Prop
  | stay (x : X) : Walk G x x 0 {x}
  | edge (e : E) : Walk G (G.a e) (G.b e) (unit e) {G.a e,G.b e}
  | rev {x y f S} : Walk G x y f S → Walk G y x f S
  | cat {x y z f g S R} : Walk G x y f S → Walk G y z g R → Walk G x z (f+g) (S∪R)

variable {G : Net X E} {x y : X} {f g : E → ℕ} {S : Finset X}
omit [Fintype X] [Fintype E] in
theorem Walk.mem (h : Walk G x y f S) : x ∈ S ∧ y ∈ S := by
  induction h with
  | stay | edge => simp
  | rev _ ih => exact ih.symm
  | cat _ _ u v => exact ⟨mem_union_left _ u.1,mem_union_right _ v.2⟩

omit [Fintype X] [Fintype E] in
theorem Walk.used (h : Walk G x y f S) {e} (p : 0 < f e) : G.a e ∈ S ∧ G.b e ∈ S := by
  induction h with
  | stay => simp at p
  | edge i =>
    have : e = i := by by_contra d; simp [unit,d] at p
    subst e; simp
  | rev _ ih => exact ih p
  | cat _ _ u v =>
    rw [Pi.add_apply] at p
    rcases Nat.add_pos_iff_pos_or_pos.mp p with a|b
    · exact ⟨mem_union_left _ (u a).1,mem_union_left _ (u a).2⟩
    exact ⟨mem_union_right _ (v b).1,mem_union_right _ (v b).2⟩

omit [DecidableEq X] [DecidableEq E] [Fintype X] in
theorem spend_add (G : Net X E) (f g : E → ℕ) :
    spend G (f+g) = spend G f + spend G g := by simp [spend,add_mul,sum_add_distrib]

omit [DecidableEq X] [Fintype X] in
theorem spend_unit (G : Net X E) (e : E) : spend G (unit e) = G.w e := by
  simp [spend,unit,ite_mul]

omit [Fintype X] in
theorem Walk.parity (h : Walk G x y f S) (z : X → ℕ) :
    ends G f z % 2 = (z x + z y) % 2 := by
  induction h with
  | stay => simp [ends];omega
  | edge => simp [ends,unit,ite_mul]
  | rev _ ih => rw [add_comm,ih]
  | @cat a b c f g _ _ _ _ u v =>
    have : ends G (f+g) z = ends G f z + ends G g z := by
      simp [ends,add_mul,sum_add_distrib]
    rw [this];omega

omit [Fintype X] [Fintype E] in
theorem Walk.const (h : Walk G x y f S) (z : X → Bool)
    (ok : ∀ e, 0 < f e → z (G.a e) = z (G.b e)) :
    ∀ i ∈ S, ∀ j ∈ S, z i = z j := by
  induction h with
  | stay => simp
  | edge e => simp [ok e (by simp [unit])]
  | rev _ ih => exact ih ok
  | @cat a b c f g A B u v hu hv =>
    have t (i) (hi : i ∈ A ∪ B) : z i = z b := by
      rcases mem_union.mp hi with ha|hb
      · exact hu (fun e p => ok e (by rw [Pi.add_apply];omega)) _ ha _ u.mem.2
      exact hv (fun e p => ok e (by rw [Pi.add_apply];omega)) _ hb _ v.mem.1
    exact fun i hi j hj => (t _ hi).trans (t _ hj).symm

omit [Fintype X] in
theorem Walk.euler (h : Walk G x x f S) (ha : ∀ i, i ∈ S) : Euler G f :=
  ⟨fun z => by rw [h.parity];omega,fun z ok i j => h.const z ok _ (ha i) _ (ha j)⟩

omit [Fintype X] [Fintype E] in
theorem Walk.cut (h : Walk G x y f S) (v : X) (hv : v ∈ S) :
    ∃ g u A B, Walk G x v g A ∧ Walk G v y u B ∧ g+u = f ∧ A∪B = S := by
  induction h with
  | stay a =>
    obtain rfl := mem_singleton.mp hv
    exact ⟨_,_,_,_,.stay _,.stay _,zero_add _,union_idempotent _⟩
  | edge e =>
    rcases mem_insert.mp hv with rfl|hv
    · exact ⟨_,_,_,_,.stay _,.edge _,zero_add _,by ext;simp⟩
    obtain rfl := mem_singleton.mp hv
    exact ⟨_,_,_,_,.edge _,.stay _,add_zero _,by ext;simp⟩
  | rev _ ih =>
    obtain ⟨g,u,A,B,a,b,c,d⟩ := ih hv
    exact ⟨_,_,_,_,b.rev,a.rev,(add_comm _ _).trans c,(union_comm _ _).trans d⟩
  | cat a b u w =>
    rcases mem_union.mp hv with ha|hb
    · obtain ⟨_,_,_,_,p,q,rfl,rfl⟩ := u ha
      exact ⟨_,_,_,_,p,q.cat b,(add_assoc _ _ _).symm,(union_assoc _ _ _).symm⟩
    obtain ⟨_,_,_,_,p,q,rfl,rfl⟩ := w hb
    exact ⟨_,_,_,_,a.cat p,q,add_assoc _ _ _,union_assoc _ _ _⟩

omit [Fintype X] [Fintype E] in
theorem Walk.rotate (h : Walk G x x f S) (v : X) (hv : v ∈ S) : Walk G v v f S := by
  obtain ⟨g,u,A,B,a,b,rfl,rfl⟩ := h.cut v hv
  rw [add_comm,union_comm]
  exact b.cat a

/-- A maximum weight subwalk cannot have distinct ends or miss a vertex. -/
theorem traverse (root : X) (ok : Euler G f) :
    ∃ g, Walk G root root g univ ∧ spend G g ≤ spend G f := by
  classical
  let can (n : ℕ) := ∃ x y g S, Walk G x y g S ∧ g ≤ f ∧ spend G f - spend G g = n
  have ne : ∃ n, can n := ⟨_,root,root,0,_,.stay _,fun _ => Nat.zero_le _,rfl⟩
  obtain ⟨x,y,g,S,h,sub,eq⟩ := Nat.find_spec ne
  have mono (l : E → ℕ) (s : l ≤ f) : spend G l ≤ spend G f :=
    sum_le_sum (fun e _ => Nat.mul_le_mul_right _ (s e))
  have stuck {u v : X} (w : Walk G u v g S) (e : E) (atEnd : G.a e = v ∨ G.b e = v) :
      g e = f e := by
    by_contra wrong
    have hsub : g + unit e ≤ f := by
      intro i
      rw [Pi.add_apply,unit]
      have lt : g i ≤ f i := sub i
      split <;> rename_i t
      · subst i;exact Nat.succ_le_of_lt (lt_of_le_of_ne lt wrong)
      omega
    have ext : ∃ v' R, Walk G u v' (g+unit e) R := by
      rcases atEnd with rfl|rfl
      · exact ⟨_,_,w.cat (.edge e)⟩
      exact ⟨_,_,w.cat (Walk.edge e).rev⟩
    obtain ⟨v',R,hh⟩ := ext
    have mn := Nat.find_min' ne (show can (spend G f - spend G (g+unit e)) from
      ⟨_,_,_,_,hh,hsub,rfl⟩)
    have := mono _ hsub
    have := G.pos e
    rw [spend_add,spend_unit] at *
    omega
  have xy : x = y := by
    by_contra d
    let z (i : X) := if i = y then 1 else (0 : ℕ)
    have same : ends G g z = ends G f z := by
      apply sum_congr rfl; intro e _
      by_cases t : G.a e = y ∨ G.b e = y
      · rw [stuck h e t]
      push Not at t
      simp [z,t.1,t.2]
    have p := h.parity z
    rw [same,ok.1 z] at p
    simp [z,d] at p
  subst y
  have full : S = univ := by
    let z (i : X) := decide (i ∈ S)
    have agree (e : E) (p : 0 < f e) : z (G.a e) = z (G.b e) := by
      by_cases t : G.a e ∈ S ∨ G.b e ∈ S
      · have w : g e = f e := by
          rcases t with a|b
          · exact stuck (h.rotate _ a) e (.inl rfl)
          exact stuck (h.rotate _ b) e (.inr rfl)
        obtain ⟨a,b⟩ := h.used (e:=e) (by omega)
        simp [z,a,b]
      push Not at t
      simp [z,t.1,t.2]
    exact eq_univ_of_forall fun i => of_decide_eq_true
      ((ok.2 z agree i x).trans (decide_eq_true h.mem.1))
  exact ⟨g,full ▸ h.rotate root (full.symm ▸ mem_univ _),mono _ sub⟩

end Journey
