module
public import TSP.Parity.BoundarySpec

@[expose] public section
noncomputable section
open Finset TSP.Mix TSP.Barrier
namespace Dense.Block
set_option maxHeartbeats 10000000
set_option maxRecDepth 5000
variable {h : ℕ}

private theorem words_ok {l cs : List ℕ} {n : ℕ} (he : cs ∈ words l n) :
    cs.length = n ∧ ∀ c ∈ cs, c ∈ l := by
  induction n generalizing cs with
  | zero =>
    change cs ∈ [[]] at he
    simp only [List.mem_singleton] at he
    simp [he]
  | succ n ih =>
    change cs ∈ l.flatMap (fun i => (words l n).map fun r => i :: r) at he
    obtain ⟨c,hc,hcs⟩ := List.mem_flatMap.mp he
    obtain ⟨cs,hword,rfl⟩ := List.mem_map.mp hcs
    obtain ⟨hl,ha⟩ := ih hword
    simpa [hc,hl] using ha

private theorem complementary (cs es : List ℕ)
    (len : cs.length = es.length)
    (hc : ∀ c ∈ cs, c ≤ 2) (he : ∀ e ∈ es, e ≤ 1) :
    let mix (n : ℕ) := if n = 1 ∨ n = 2 then 1 else 0
    let t := List.zipWith Nat.add cs es
    let u := List.zipWith Nat.add (cs.map (2-·)) (es.map (1-·))
    (u.map mix).sum = (t.map mix).sum ∧
      (t.map (· % 2)).sum + (u.map (· % 2)).sum = es.length := by
  induction cs generalizing es with
  | nil => cases es <;> simp_all
  | cons c cs ih =>
    cases es with
    | nil => simp at len
    | cons e es =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.forall_mem_cons] at hc he
      have tail := ih es len hc.2 he.2
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, List.length_cons]
      have := hc.1
      have := he.1
      rw [show c.add e = c + e from rfl, show (2-c).add (1-e) = (2-c) + (1-e) from rfl]
      split_ifs <;> omega

private theorem hubs (hh : h = 4 ∨ h = 6) :
    ∀ es ∈ masks h, es.map (1-·) ∈ masks h ∧
      (assignment h [] (es.map (1-·))).1 = (assignment h [] es).1 := by
  rcases hh with rfl|rfl <;> decide +kernel

theorem complement (hh : h = 4 ∨ h = 6) (s : Bits h) {es : List ℕ} (he : es ∈ masks h) :
    let t : Bits h := fun i a j => !(s i a j)
    let fs := es.map (1-·)
    fs ∈ masks h ∧ mixed t fs = mixed s es ∧ ports s es + ports t fs = h := by
  let t : Bits h := fun i a j => !(s i a j)
  have flip : ∀ a : Arm, pair (fun b j => !(a b j)) = 2 - pair a := by decide +kernel
  have keep : ∀ a : Leaf, split (fun j => !(a j)) = split a := by decide +kernel
  have cnt : counts t = (counts s).map (2-·) := by
    simp only [counts, List.map_ofFn, Function.comp_def, t, flip]
  have eq : splits t = splits s := by simp only [splits, t, keep]
  have all : ∀ a : Arm, pair a ≤ 2 := by decide +kernel
  have bound : ∀ c ∈ counts s, c ≤ 2 := by
    intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact all _
  obtain ⟨len,b⟩ := words_ok (List.mem_filter.mp he).1
  have z := complementary (counts s) es (by simp [counts,len]) bound (fun e h => by
    have := b e h
    simp at this
    omega)
  obtain ⟨e,a⟩ := hubs hh es he
  simp only [assignment, List.zipWith_nil_left, List.map_nil, List.sum_nil, add_zero] at a
  refine ⟨e,?_,?_⟩
  · change mixed t _ = _
    rw [mixed, mixed, eq, cnt]
    exact congrArg (splits s + ·) (congrArg₂ Nat.add a z.1)
  · change ports s es + ports t _ = _
    rw [ports, ports, cnt]
    exact z.2.trans len

end Dense.Block
