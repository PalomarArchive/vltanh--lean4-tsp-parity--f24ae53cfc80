module
public import TSP.Parity.BoundaryFlip

@[expose] public section
noncomputable section
open Finset TSP.Mix TSP.Barrier
namespace Dense.Block
set_option maxHeartbeats 2000000
variable {h : ℕ} {x z v : ℝ}

private theorem max_nn (z v : ℝ) (l : List MD) : 0 ≤ maximum z v l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact ih.trans (le_max_right _ _)

private theorem max_mem (z v : ℝ) {md : MD} {l : List MD} (hm : md ∈ l) :
    z^md.1*v^md.2 ≤ maximum z v l := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    rcases List.mem_cons.mp hm with rfl|hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

theorem value_nn (hx : 0 < x) (hz : 0 < z) (_hv : 1 ≤ v) (s : Bits h) :
    0 ≤ value x z v s :=
  mul_nonneg (by positivity) (max_nn _ _ _)

theorem pay (hx : 0 < x) (hz : 0 < z) (_hv : 1 ≤ v) (s : Bits h) {es : List ℕ}
    (he : es ∈ masks h) : x^ones s * z^mixed s es * v^ports s es ≤ value x z v s := by
  rw [mixed, ports, pow_add, ← mul_assoc, mul_assoc _ (z^_) (v^_)]
  exact mul_le_mul_of_nonneg_left
    (max_mem z v (List.mem_map.mpr ⟨es,he,rfl⟩)) (by positivity)

private theorem max_le {t : ℝ} (lt : 0 ≤ t) {l : List MD}
    (b : ∀ a ∈ l, z^a.1 * v^a.2 ≤ t) : maximum z v l ≤ t := by
  induction l with
  | nil => exact lt
  | cons a l ih =>
    rw [List.forall_mem_cons] at b
    exact _root_.max_le b.1 (ih b.2)

/-- An option with fewer mixed vertices and larger port surplus has at
    least the same weight when z v ≤ 1 ≤ v. -/
private theorem improves (hz : 0 < z) (hv : 1 ≤ v) (hb : z*v ≤ 1)
    {a b : MD} (h : dominates a b = true) :
    z^b.1*v^b.2 ≤ z^a.1*v^a.2 := by
  simp only [dominates, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h.1
  have nv : 0 ≤ v := by linarith
  calc
    _ ≤ z^b.1 * v^(a.2+n) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hv (by omega)) (by positivity)
    _ = z^a.1 * v^a.2 * (z*v)^n := by rw [hn,pow_add,pow_add,mul_pow]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hb)

private theorem push_bound (hz : 0 < z) (hv : 1 ≤ v) (hb : z*v ≤ 1) (xs : List MD) (a : MD) :
    max (z^a.1*v^a.2) (maximum z v xs) ≤ maximum z v (push xs a) := by
  unfold push
  split
  · rename_i e
    obtain ⟨b,hb',dom⟩ := List.any_eq_true.mp e
    exact _root_.max_le ((improves hz hv hb dom).trans (max_mem _ _ hb')) le_rfl
  · let ys := xs.filter (fun b => !dominates a b)
    let l := (ys.filter (fun b => b.1 < a.1)) ++ [a] ++ (ys.filter (fun b => a.1 < b.1))
    have ha : z^a.1*v^a.2 ≤ maximum z v l := max_mem _ _ (by simp [l])
    refine _root_.max_le ha (max_le (max_nn _ _ _) ?_)
    intro b h
    by_cases d : dominates a b = true
    · exact (improves hz hv hb d).trans ha
    have mem : b ∈ ys := List.mem_filter.mpr ⟨h,by simp [d]⟩
    by_cases e : a.1 = b.1
    · have g : dominates b a = true := by simp [dominates] at d ⊢; omega
      have h' : ∃ c ∈ xs, dominates c a = true := ⟨b,h,g⟩
      exact False.elim (by rename_i no; exact no (List.any_eq_true.mpr h'))
    apply max_mem
    change b ∈ l
    rcases lt_or_gt_of_ne e with lt|lt <;> simp [l,mem,lt]

private theorem scan (hz : 0 < z) (hv : 1 ≤ v) (hb : z*v ≤ 1)
    (f : List ℕ → MD) (es : List (List ℕ)) (xs : List MD) :
    max (maximum z v (es.map f)) (maximum z v xs) ≤
      maximum z v (es.foldl (fun l e => push l (f e)) xs) := by
  induction es generalizing xs with
  | nil => exact _root_.max_le (max_nn _ _ _) le_rfl
  | cons e es ih =>
    have step := push_bound hz hv hb xs (f e)
    have tail := ih (push xs (f e))
    apply le_trans _ tail
    rw [List.map_cons]
    exact _root_.max_le
      (_root_.max_le ((le_max_left _ _).trans (step.trans (le_max_right _ _))) (le_max_left _ _))
      ((le_max_right _ _).trans (step.trans (le_max_right _ _)))

private def term (h : ℕ) (x z v : ℝ) (a : Profile) :=
  a.2.1 * (1+3*x^2*z)^(2*h-a.1) * (x^3+3*x*z)^a.1 * maximum z v a.2.2

private theorem count_sum (l : List Profile) :
    count h x z v l = (l.map (term h x z v)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (term h x z v a + ·) ih

private def key (a : Profile) := (a.1,a.2.2)

private theorem collect_step (a : Profile) (xs : List Profile) (d : (xs.map key).Nodup) :
    ((collect xs a).map key).Nodup ∧
    term h x z v a + count h x z v xs = count h x z v (collect xs a) := by
  let t := term h x z v
  let same (b : Profile) := a.1 == b.1 && a.2.2 == b.2.2
  have same_eq (b : Profile) : same b = true ↔ key b = key a := by
    rw [show key b = key a ↔ key a = key b from eq_comm]
    simp [same,key]
  have mem : xs.any same = true ↔ key a ∈ xs.map key := by
    simp only [List.any_eq_true,List.mem_map,same_eq]
  rw [count_sum,count_sum]
  simp only [collect]
  split
  · rename_i good
    change xs.any same = true at good
    let add (b : Profile) := if same b then (b.1,b.2.1+a.2.1,b.2.2) else b
    have eq (b : Profile) : t (add b) = (if key b = key a then t a else 0) + t b := by
      simp only [← same_eq b]
      by_cases h : same b = true
      · have k := h
        simp only [same,Bool.and_eq_true,beq_iff_eq] at k
        simp only [add, h, ↓reduceIte, t, term, k.1, k.2, Nat.cast_add]
        ring
      · simp [add,h]
    constructor
    · change ((xs.map add).map key).Nodup
      have identical : key ∘ add = key := by
        funext b
        change key (add b) = _
        unfold add
        split <;> rfl
      rwa [List.map_map,identical]
    change t a + (xs.map t).sum = ((xs.map add).map t).sum
    rw [List.map_map]
    simp only [Function.comp_def,eq,List.sum_map_add]
    have val := List.sum_map_ite_eq (xs.map key) (fun _ => t a) (fun _ => (0:ℝ)) (key a)
    let : BEq (ℕ × List MD) := ⟨fun a b => decide (a = b)⟩
    let : LawfulBEq (ℕ × List MD) := by constructor; simp
    rw [List.count_eq_one_of_mem d (mem.mp good)] at val
    simp [Function.comp_def] at val
    rw [val]
  · rename_i no
    have absent : key a ∉ xs.map key := mt mem.mpr no
    constructor
    · rw [List.map_append,List.map_singleton,List.nodup_append_comm]
      exact List.nodup_cons.mpr ⟨absent,d⟩
    · simp [add_comm]

private theorem collect_all (ws : List (List ℕ)) (xs : List Profile)
    (d : (xs.map key).Nodup) :
    (ws.map (fun cs => term h x z v (oneProfile h cs))).sum + count h x z v xs =
      count h x z v (ws.foldl (fun ps cs => collect ps (oneProfile h cs)) xs) := by
  induction ws generalizing xs with
  | nil => simp
  | cons a ws ih =>
    obtain ⟨d',step⟩ := collect_step (h := h) (x := x) (z := z) (v := v) (oneProfile h a) xs d
    rw [List.foldl_cons, ← ih _ d',List.map_cons,List.sum_cons,add_right_comm,add_comm,step]

private theorem split_word {A : Type} [Fintype A] {n : ℕ} (f : (Fin (n+1) → A) → ℝ) :
    ∑ s, f s = ∑ a : A, ∑ t : Fin n → A, f (Fin.cons a t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp f,Fintype.sum_prod_type]
  rfl

/-- Even and odd triples contribute the two leaf polynomials. -/
private theorem leaf_sum (x z : ℝ) (f : ℕ → ℝ) :
    (∑ t : Leaf, x^weight t * z^split t * f (weight t % 2)) =
      (1+3*x^2*z)*f 0 + (x^3+3*x*z)*f 1 := by
  unfold Leaf
  simp only [split_word,Fintype.sum_unique,Fintype.sum_bool]
  simp [weight,split,Fin.sum_univ_succ]
  ring

private theorem arm_sum (x z : ℝ) (f : ℕ → ℝ) :
    (∑ a : Arm, x^(∑ b, weight (a b)) * z^(∑ b, split (a b)) * f (pair a)) =
      (1+3*x^2*z)^2*f 0 + 2*(1+3*x^2*z)*(x^3+3*x*z)*f 1 + (x^3+3*x*z)^2*f 2 := by
  rw [← (Equiv.boolArrowEquivProd Leaf).symm.sum_comp, Fintype.sum_prod_type]
  have rearrange (a b : Leaf) :
      x^(weight a + weight b) * z^(split a + split b) * f (weight a % 2 + weight b % 2) =
      x^weight a * z^split a * (x^weight b * z^split b * f (weight a % 2 + weight b % 2)) := by
    simp only [pow_add]
    ring
  simp only [pair,Fintype.sum_bool]
  rw [sum_comm]
  change (∑ a : Leaf, ∑ b : Leaf, x^(weight a + weight b) * z^(split a + split b) *
      f (weight a % 2 + weight b % 2)) = _
  simp_rw [rearrange,← Finset.mul_sum]
  have step (u : ℕ) := leaf_sum x z (fun i => f (u+i))
  simp_rw [step]
  rw [leaf_sum x z (fun i => (1+3*x^2*z)*f (i+0) + (x^3+3*x*z)*f (i+1))]
  norm_num
  ring

private def coeff (h : ℕ) (x z : ℝ) (cs : List ℕ) :=
  2^(cs.filter (· == 1)).length * (1+3*x^2*z)^(2*h-cs.sum) * (x^3+3*x*z)^cs.sum

private theorem words_step (n : ℕ) :
    words [0,1,2] (n+1) =
      (words [0,1,2] n).map (0 :: ·) ++
        ((words [0,1,2] n).map (1 :: ·) ++ (words [0,1,2] n).map (2 :: ·)) := by
  change _ ++ (_ ++ (_ ++ [])) = _
  rw [List.append_nil]
  rfl

private theorem words_sum {cs : List ℕ} (hw : cs ∈ words [0,1,2] h) :
    cs.sum ≤ 2*h := by
  induction h generalizing cs with
  | zero =>
    change cs ∈ [[]] at hw
    simp at hw
    simp [hw]
  | succ n ih =>
    simp only [words_step,List.mem_append,List.mem_map] at hw
    rcases hw with ⟨l,m,rfl⟩|⟨l,m,rfl⟩|⟨l,m,rfl⟩ <;>
      rw [List.sum_cons] <;> have := ih m <;> omega

private theorem prefixed (x z : ℝ) (f : List ℕ → ℝ) (c h : ℕ) (hc : c ≤ 2) :
    ((words [0,1,2] h).map (fun cs => coeff (h+1) x z (c::cs) * f (c::cs))).sum =
      coeff 1 x z [c] * ((words [0,1,2] h).map (fun cs => coeff h x z cs * f (c::cs))).sum := by
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cs hw
  have := words_sum hw
  have e : 2*(h+1) - (c+cs.sum) = (2-c) + (2*h-cs.sum) := by omega
  simp only [coeff,List.sum_cons,List.sum_nil,add_zero,e,pow_add]
  simp only [List.filter_cons,List.filter_nil]
  split <;> simp only [List.length_nil,List.length_cons,pow_succ] <;> ring

private theorem leaf_expansion (x z : ℝ) (h : ℕ) (f : List ℕ → ℝ) :
    (∑ s : Bits h, x^ones s * z^splits s * f (counts s)) =
      ((words [0,1,2] h).map (fun cs => coeff h x z cs * f cs)).sum := by
  induction h generalizing f with
  | zero => simp [ones,splits,counts,words,coeff]
  | succ n ih =>
    rw [split_word]
    let G := fun c : ℕ => ∑ s : Bits n, x^ones s * z^splits s * f (c :: counts s)
    have step (a : Arm) :
        (∑ s : Bits n, x^ones (Fin.cons a s) * z^splits (Fin.cons a s) *
          f (counts (Fin.cons a s))) =
        x^(∑ b, weight (a b)) * z^(∑ b, split (a b)) * G (pair a) := by
      unfold G
      rw [Finset.mul_sum]
      refine sum_congr rfl fun s _ => ?_
      simp only [ones,splits,counts,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
        List.ofFn_succ,pow_add,weight]
      ring
    simp_rw [step]
    rw [arm_sum,words_step,List.map_append,List.map_append,List.sum_append,List.sum_append]
    simp only [List.map_map,Function.comp_def]
    rw [prefixed _ _ _ 0 n (by decide),prefixed _ _ _ 1 n (by decide),
      prefixed _ _ _ 2 n (by decide)]
    have ge (c : ℕ) := ih (fun cs => f (c::cs))
    unfold G
    simp_rw [ge]
    simp only [show coeff 1 x z [0] = (1+3*x^2*z)^2 by simp [coeff],
      show coeff 1 x z [1] = 2*(1+3*x^2*z)*(x^3+3*x*z) by simp [coeff],
      show coeff 1 x z [2] = (x^3+3*x*z)^2 by simp [coeff], add_assoc]

/-- For each string of arm counts the leaf weights factor, the Pareto
    scan keeps a maximizing mask and profile aggregation adds multiplicities. -/
theorem value_le (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v) (hb : z*v ≤ 1) :
    (∑ s : Bits h, value x z v s) ≤ count h x z v (enumerate h) := by
  let f cs := maximum z v ((masks h).map (assignment h cs))
  have one (cs : List ℕ) : coeff h x z cs * f cs ≤ term h x z v (oneProfile h cs) := by
    have eq : term h x z v (oneProfile h cs) =
        coeff h x z cs * maximum z v ((oneProfile h cs).2.2) := by
      simp only [term,oneProfile,coeff,Nat.cast_pow,Nat.cast_ofNat]
    rw [eq]
    apply mul_le_mul_of_nonneg_left _ (by unfold coeff; positivity)
    exact (le_max_left _ _).trans (scan hz hv hb (assignment h cs) (masks h) [])
  change (∑ s : Bits h, x^ones s * z^splits s * f (counts s)) ≤ _
  rw [leaf_expansion]
  have all (l : List (List ℕ)) : (l.map (fun cs => coeff h x z cs * f cs)).sum ≤
      (l.map (fun cs => term h x z v (oneProfile h cs))).sum := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih => exact add_le_add (one a) ih
  have val := collect_all (h := h) (x := x) (z := z) (v := v) (words [0,1,2] h) [] (by simp)
  rw [show count h x z v [] = 0 from rfl,add_zero] at val
  exact (all _).trans_eq val

private theorem retained (f : List ℕ → MD) (es : List (List ℕ)) (xs : List MD) {a : MD}
    (ha : a ∈ es.foldl (fun l e => push l (f e)) xs) : a ∈ es.map f ∨ a ∈ xs := by
  induction es generalizing xs with
  | nil => exact Or.inr ha
  | cons e es ih =>
    rw [List.map_cons, List.mem_cons]
    rcases ih (push xs (f e)) ha with b|b
    · exact .inl (.inr b)
    unfold push at b
    split at b
    · exact .inr b
    simp only [List.mem_append,List.mem_singleton,List.mem_filter] at b
    rcases b with (⟨⟨m,_⟩,_⟩|m)|⟨⟨m,_⟩,_⟩
    · exact .inr m
    · exact .inl (.inl m)
    · exact .inr m

/-- Every retained option is attained, even for weights outside the
    region where Pareto pruning preserves a maximizing option. -/
theorem count_le (hx : 0 < x) (hz : 0 < z) (v : ℝ) :
    count h x z v (enumerate h) ≤ ∑ s : Bits h, value x z v s := by
  let f cs := maximum z v ((masks h).map (assignment h cs))
  have one (cs : List ℕ) : term h x z v (oneProfile h cs) ≤ coeff h x z cs * f cs := by
    have eq : term h x z v (oneProfile h cs) =
        coeff h x z cs * maximum z v ((oneProfile h cs).2.2) := by
      simp only [term,oneProfile,coeff,Nat.cast_pow,Nat.cast_ofNat]
    rw [eq]
    apply mul_le_mul_of_nonneg_left _ (by unfold coeff; positivity)
    refine max_le (max_nn _ _ _) fun a ha => ?_
    have m := retained (assignment h cs) (masks h) [] ha
    exact max_mem z v (m.resolve_right (by simp))
  change _ ≤ ∑ s : Bits h, x^ones s * z^splits s * f (counts s)
  rw [leaf_expansion]
  have all (l : List (List ℕ)) : (l.map (fun cs => term h x z v (oneProfile h cs))).sum ≤
      (l.map (fun cs => coeff h x z cs * f cs)).sum := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih => exact add_le_add (one a) ih
  have val := collect_all (h := h) (x := x) (z := z) (v := v) (words [0,1,2] h) [] (by simp)
  rw [show count h x z v [] = 0 from rfl,add_zero] at val
  exact (all _).trans' val.ge

theorem value_eq (hx : 0 < x) (hz : 0 < z) (hv : 1 ≤ v) (hb : z*v ≤ 1) :
    (∑ s : Bits h, value x z v s) = count h x z v (enumerate h) :=
  le_antisymm (value_le hx hz hv hb) (count_le hx hz v)

end Dense.Block
