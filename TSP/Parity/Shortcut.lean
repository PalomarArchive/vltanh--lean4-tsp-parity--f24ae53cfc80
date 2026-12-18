module
public import TSP.Parity.Euler

@[expose] public section
noncomputable section
namespace Journey
open Finset
set_option maxHeartbeats 2000000
variable {X E : Type} [DecidableEq X] [DecidableEq E] [Fintype X] [Fintype E]
variable {G : Net X E} {x y : X} {f : E → ℕ} {S : Finset X} {d : X → X → ℕ}

def Shortest (G : Net X E) (d : X → X → ℕ) :=
  (∀ x y, ∃ f S, Walk G x y f S ∧ spend G f = d x y) ∧
  (∀ x y f S, Walk G x y f S → d x y ≤ spend G f)

omit [Fintype X] in
theorem reachable (root : X) (hf : Walk G root root f S) (all : ∀ v, v ∈ S) (x y : X) :
    ∃ n, ∃ g A, Walk G x y g A ∧ spend G g = n := by
  obtain ⟨g,_,A,_,u,_,_,_⟩ := (hf.rotate x (all x)).cut y (all y)
  exact ⟨_,g,A,u,rfl⟩

omit [Fintype X] in
theorem no_free (h : Walk G x y f S) (z : spend G f = 0) : x = y := by
  induction h with
  | stay => rfl
  | edge e => rw [spend_unit] at z;exact False.elim ((G.pos e).ne' z)
  | rev _ ih => exact (ih z).symm
  | cat _ _ a b => rw [spend_add] at z;exact (a (by omega)).trans (b (by omega))

omit [Fintype X] in
theorem metric_of_shortest (h : Shortest G d) : Metric d := by
  refine ⟨fun x y => ?_,fun x y => ?_,fun x y z => ?_⟩
  · obtain ⟨f,S,w,eq⟩ := h.1 x y
    refine ⟨fun e => no_free w (eq.trans e),?_⟩
    rintro rfl
    exact Nat.eq_zero_of_le_zero (by simpa [spend] using h.2 _ _ _ _ (.stay x))
  · obtain ⟨_,_,a,e⟩ := h.1 x y
    obtain ⟨_,_,b,t⟩ := h.1 y x
    exact le_antisymm ((h.2 _ _ _ _ b.rev).trans_eq t) ((h.2 _ _ _ _ a.rev).trans_eq e)
  obtain ⟨_,_,a,e⟩ := h.1 x y
  obtain ⟨_,_,b,t⟩ := h.1 y z
  exact (h.2 _ _ _ _ (a.cat b)).trans_eq (by rw [spend_add,e,t])

theorem metric_exists (root : X) (ok : Euler G f) : ∃ d, Shortest G d ∧ Metric d := by
  classical
  obtain ⟨g,w,_⟩ := traverse root ok
  have reach := reachable root w mem_univ
  let d (x y : X) := Nat.find (reach x y)
  have h : Shortest G d := ⟨fun x y => Nat.find_spec (reach x y),
    fun x y f S u => Nat.find_min' (reach x y) ⟨_,_,u,rfl⟩⟩
  exact ⟨d,h,metric_of_shortest h⟩

omit [DecidableEq X] [Fintype X] in
theorem fare_cat (d : X → X → ℕ) (x y z : X) (l r : List X) :
    fare d x (l ++ y::r) z = fare d x l y + fare d y r z := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp [fare,ih,Nat.add_assoc]

def Covers (d : X → X → ℕ) (x y : X) (S : Finset X) (n : ℕ) :=
  ∃ l : List X, (∀ v ∈ S, v = x ∨ v = y ∨ v ∈ l) ∧ fare d x l y ≤ n

omit [DecidableEq E] [Fintype X] [Fintype E] in
theorem covers_cat {z : X} {R : Finset X} {n m : ℕ}
    (a : Covers d x y S n) (b : Covers d y z R m) : Covers d x z (S∪R) (n+m) := by
  obtain ⟨l,hl,al⟩ := a
  obtain ⟨r,hr,br⟩ := b
  refine ⟨l ++ y::r, fun v hv => ?_,by rw [fare_cat]; omega⟩
  simp only [List.mem_append,List.mem_cons]
  rcases mem_union.mp hv with u|u
  · have := hl v u; tauto
  have := hr v u; tauto

omit [Fintype X] in
theorem quote_walk (sh : Shortest G d) (h : Walk G x y f S) :
    Covers d x y S (spend G f) ∧ Covers d y x S (spend G f) := by
  induction h with
  | stay x =>
    exact ⟨⟨[],by simp,sh.2 _ _ _ _ (.stay _)⟩,⟨[],by simp,sh.2 _ _ _ _ (.stay _)⟩⟩
  | edge e =>
    exact ⟨⟨[],by simp,sh.2 _ _ _ _ (.edge _)⟩,
      ⟨[],by simp,sh.2 _ _ _ _ (Walk.edge _).rev⟩⟩
  | rev _ ih => exact ih.symm
  | cat _ _ a b =>
    rw [spend_add]
    exact ⟨covers_cat a.1 b.1,by rw [union_comm,add_comm];exact covers_cat b.2 a.2⟩

omit [DecidableEq X] [Fintype X] in
theorem skip (h : Metric d) (x y z : X) (l : List X) :
    fare d x l z ≤ d x y + fare d y l z := by
  cases l with
  | nil => exact h.2.2 _ _ _
  | cons a l => simp only [fare];have := h.2.2 x y a;omega

omit [DecidableEq X] [Fintype X] in
theorem shortcut (h : Metric d) (root : X) (l : List X) :
    ∃ r : List X, r.Nodup ∧ root ∉ r ∧
      (∀ v ∈ l, v = root ∨ v ∈ r) ∧ ∀ x, fare d x r root ≤ fare d x l root := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨r,n,u,v,t⟩ := ih
    by_cases e : a = root ∨ a ∈ r
    · refine ⟨r,n,u,fun i hi => ?_,fun x => ?_⟩
      · rcases List.mem_cons.mp hi with rfl|hi
        · exact e
        exact v i hi
      rw [fare]
      exact (skip h x a root r).trans (Nat.add_le_add_left (t a) _)
    push Not at e
    refine ⟨a::r,List.nodup_cons.mpr ⟨e.2,n⟩,by simp [Ne.symm e.1,u],?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact .inr (by simp)
      exact (v _ hi).imp_right (List.mem_cons_of_mem _)
    intro x; simp only [fare];exact Nat.add_le_add_left (t a) _

theorem to_tour (sh : Shortest G d) (root : X) (ok : Euler G f) :
    ∃ l, Tour root l ∧ fare d root l root ≤ spend G f := by
  obtain ⟨g,w,c⟩ := traverse root ok
  obtain ⟨s,u,cs⟩ := (quote_walk sh w).1
  obtain ⟨r,n,m,v,t⟩ := shortcut (metric_of_shortest sh) root s
  refine ⟨r,⟨n,m,fun x => ?_⟩,(t _).trans (cs.trans c)⟩
  rcases u x (mem_univ _) with e|e|e
  · exact .inl e
  · exact .inl e
  exact v x e

omit [Fintype X] in
theorem expand_fare (h : Shortest G d) (l : List X) (x y : X) :
    ∃ f S, Walk G x y f S ∧ spend G f = fare d x l y ∧ ∀ v ∈ l, v ∈ S := by
  induction l generalizing x with
  | nil =>
    obtain ⟨f,S,w,t⟩ := h.1 x y
    exact ⟨f,S,w,t,by simp⟩
  | cons a l ih =>
    obtain ⟨f,S,w,t⟩ := h.1 x a
    obtain ⟨g,R,u,z,m⟩ := ih a
    refine ⟨_,_,w.cat u,by rw [spend_add,t,z,fare],?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact mem_union_left _ w.mem.2
    exact mem_union_right _ (m _ hv)

omit [Fintype X] in
theorem to_euler (sh : Shortest G d) {root : X} {l : List X} (h : Tour root l) :
    ∃ f, Euler G f ∧ spend G f = fare d root l root := by
  obtain ⟨f,S,w,t,m⟩ := expand_fare sh l root root
  refine ⟨f,w.euler (fun v => ?_),t⟩
  rcases h.2.2 v with rfl|hv
  · exact w.mem.1
  exact m _ hv
end Journey
