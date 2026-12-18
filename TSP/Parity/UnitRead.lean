module
public import TSP.Parity.UnitNet

@[expose] public section
noncomputable section
namespace UnitNet
open Finset Journey
set_option maxHeartbeats 1500000
variable {X E : Type} [DecidableEq X] [DecidableEq E] [Fintype E] [Fintype X]
  {G : Net X E} {f g : E → ℕ} {x y : X}

def Fixed (G : Net X E) (f : E → ℕ) (d : X → ℕ) (z : X → Bool) :=
  (∀ e, 0 < f e → z (G.a e) = z (G.b e)) ∧ (∀ i, 0 < d i → z i = false)

theorem step (G : Net X E) (ne : x ≠ y) :
    ∃ f d j, two G x y = 1+j ∧ (∑ v, d v) = 2*j ∧
      (∀ v, deg G f v + d v = pt x v + pt y v) ∧
      ∀ z, Fixed G f d z → z x = z y := by
  classical
  by_cases a : Adj G x y
  · obtain ⟨e,h⟩ := a
    refine ⟨unit e,0,0,by simp [two,ne,show Adj G x y from ⟨e,h⟩],by simp,?_,?_⟩
    · intro v
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [deg_edge,add_comm]
    intro z t
    have eq := t.1 e (by simp [unit])
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [eq]
  refine ⟨0,fun v => pt x v + pt y v,1,by simp [two,ne,a],?_,?_,?_⟩
  · simp [pt,sum_add_distrib]
  · intro v; simp [deg,ends]
  intro z t
  rw [t.2 x (by simp [pt]),t.2 y (by simp [pt])]

omit [Fintype X] [Fintype E] [DecidableEq X] [DecidableEq E] in
theorem divide {u v : X → ℕ} {z : X → Bool} (h : Fixed G (f+g) (u+v) z) :
    Fixed G f u z ∧ Fixed G g v z := by
  exact ⟨⟨fun i p => h.1 i (by simp [p]),fun i p => h.2 i (by simp [p])⟩,
    ⟨fun i p => h.1 i (by simp [p]),fun i p => h.2 i (by simp [p])⟩⟩

theorem trace (G : Net X E) (l : List X) (nd : (x::l).Nodup)
    (out : y ∉ l) (ne : l = [] → x ≠ y) :
    ∃ f d j, fare (two G) x l y = l.length+1+j ∧ (∑ v, d v) = 2*j ∧
      (∀ v, deg G f v + d v = pt x v + pt y v + 2*l.count v) ∧
      ∀ z, Fixed G f d z → z x = z y ∧ ∀ v ∈ l, z v = z y := by
  induction l generalizing x with
  | nil =>
    obtain ⟨f,d,j,h,p,t,z⟩ := step G (ne rfl)
    exact ⟨f,d,j,h,p,by simpa,fun _ u => ⟨z _ u,by simp⟩⟩
  | cons a l ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons,not_or] at n out
    obtain ⟨f,u,i,c,h,p,b⟩ := step G n.1
    obtain ⟨g,v,j,t,r,s,e⟩ := ih nd out.2 (fun _ => Ne.symm out.1)
    refine ⟨f+g,u+v,i+j,?_,?_,?_,?_⟩
    · rw [fare,c,t,List.length_cons];omega
    · simp [sum_add_distrib,h,r,mul_add]
    · intro q
      rw [deg_add,Pi.add_apply,List.count_cons]
      have z : (if (a == q) then 1 else 0 : ℕ) = pt a q := by simp [pt]
      have := p q
      have := s q
      omega
    intro z w
    obtain ⟨p,q⟩ := divide w
    obtain ⟨aa,bb⟩ := e z q
    exact ⟨(b z p).trans aa,fun i hi => (List.mem_cons.mp hi).elim
      (fun eq => eq.symm ▸ aa) (bb i)⟩

def Tight (G : Net X E) (f : E → ℕ) (d : X → ℕ) :=
  (∀ v, deg G f v + d v = 2) ∧ ∀ z, Fixed G f d z → ∀ x y, z x = z y

theorem lower [Nontrivial X] (G : Net X E) {l : List X} (tour : Tour x l) :
    ∃ f d j, Tight G f d ∧ fare (two G) x l x = Fintype.card X + j ∧ ∑ v, d v = 2*j := by
  have nd := List.nodup_cons.mpr (And.intro tour.2.1 tour.1)
  have full (v) : v ∈ x::l := List.mem_cons.mpr (tour.2.2 v)
  have len : (x::l).length = Fintype.card X := by
    rw [← List.toFinset_card_of_nodup nd,eq_univ_of_forall (fun i => List.mem_toFinset.mpr (full i)),card_univ]
  obtain ⟨f,d,j,c,tot,h,t⟩ := trace G l nd tour.2.1 (by
    intro e _
    obtain ⟨v,u⟩ := exists_ne x
    simpa [e,u] using full v)
  refine ⟨f,d,j,⟨?_,?_⟩,by rw [c,← len,List.length_cons],tot⟩
  · intro v
    have count := List.count_eq_one_of_mem nd (full v)
    simp [List.count_cons] at count
    rw [h,pt]; split_ifs <;> split_ifs at count <;> omega
  intro z hz u v
  have same (i) : z i = z x := (tour.2.2 i).elim (fun e => congrArg z e) ((t z hz).2 _)
  rw [same u,same v]
end UnitNet
