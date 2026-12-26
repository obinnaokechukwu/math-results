module

public import Init

@[expose] public section

namespace TwoTapes.AdaptiveCube

def countOn (pick : W → Bool) (ws : List W) : Nat := (ws.filter pick).length

theorem countOn_congr_on (p q : W → Bool) (ws : List W)
    (h : ∀ w ∈ ws, p w = q w) : countOn p ws = countOn q ws := by
  unfold countOn
  rw [List.filter_congr h]

theorem countOn_or_disjoint (p q : W → Bool) (ws : List W)
    (disjoint : ∀ w ∈ ws, p w = true → q w = false) :
    countOn (fun w => p w || q w) ws = countOn p ws + countOn q ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      have ht := ih (fun v hv => disjoint v (List.mem_cons_of_mem _ hv))
      have hd := disjoint w (List.mem_cons_self ..)
      cases hp : p w <;> cases hq : q w <;> simp [countOn, hp, hq] at * <;> omega

def acceptsOn [DecidableEq Leaf] (eval : W → Leaf) (accept : Leaf → Bool)
    (support : List Leaf) (w : W) : Bool :=
  decide (eval w ∈ support) && accept (eval w)

def oneLeaf [DecidableEq Leaf] (eval : W → Leaf) (accept : Leaf → Bool)
    (l : Leaf) (w : W) : Bool :=
  decide (eval w = l) && accept l

theorem countOn_support_cons [DecidableEq Leaf] (eval : W → Leaf) (accept : Leaf → Bool)
    (l : Leaf) (ls : List Leaf) (notTail : l ∉ ls) (ws : List W) :
    countOn (acceptsOn eval accept (l::ls)) ws =
      countOn (oneLeaf eval accept l) ws + countOn (acceptsOn eval accept ls) ws := by
  have hp : countOn (acceptsOn eval accept (l::ls)) ws =
      countOn (fun w => oneLeaf eval accept l w || acceptsOn eval accept ls w) ws := by
    apply countOn_congr_on
    intro w _
    by_cases he : eval w = l
    · simp [acceptsOn, oneLeaf, he, notTail]
    · simp [acceptsOn, oneLeaf, he]
  rw [hp]
  apply countOn_or_disjoint
  intro w _ h
  have hand : (decide (eval w = l) && accept l) = true := h
  have eq : eval w = l := of_decide_eq_true (Bool.and_eq_true_iff.mp hand).1
  simp [acceptsOn, eq, notTail]

/-- Same finite outcome law by partition into individual complete replay labels.
The support must list distinct labels and cover the evaluations from both cubes. -/
theorem normalized_list_outcome_count [DecidableEq Leaf]
    (left : X → Leaf) (right : Y → Leaf) (xs : List X) (ys : List Y)
    (support : List Leaf) (unique : support.Nodup)
    (lSize rSize : Nat)
    (fiber : ∀ l ∈ support,
      countOn (fun x => decide (left x = l)) xs * rSize =
        countOn (fun y => decide (right y = l)) ys * lSize)
    (accept : Leaf → Bool) :
    countOn (acceptsOn left accept support) xs * rSize =
      countOn (acceptsOn right accept support) ys * lSize := by
  induction support with
  | nil =>
      have zl : countOn (acceptsOn left accept []) xs = countOn (fun _ => false) xs :=
        countOn_congr_on _ _ _ (by intro w _; simp [acceptsOn])
      have zr : countOn (acceptsOn right accept []) ys = countOn (fun _ => false) ys :=
        countOn_congr_on _ _ _ (by intro w _; simp [acceptsOn])
      rw [zl, zr]
      unfold countOn
      have fx : xs.filter (fun _ => false) = [] :=
        List.filter_eq_nil_iff.mpr (by intro w hw; decide)
      have fy : ys.filter (fun _ => false) = [] :=
        List.filter_eq_nil_iff.mpr (by intro w hw; decide)
      simp only [fx, fy, List.length_nil, Nat.zero_mul]
  | cons l ls ih =>
      have split := List.nodup_cons.mp unique
      rw [countOn_support_cons left accept l ls split.1,
        countOn_support_cons right accept l ls split.1, Nat.add_mul, Nat.add_mul]
      have rest := ih split.2 (fun a ha => fiber a (List.mem_cons_of_mem _ ha))
      have head := fiber l (List.mem_cons_self ..)
      cases h : accept l with
      | false =>
          have zl : countOn (oneLeaf left accept l) xs = 0 := by simp [countOn, oneLeaf, h]
          have zr : countOn (oneLeaf right accept l) ys = 0 := by simp [countOn, oneLeaf, h]
          rw [zl, zr, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
          exact rest
      | true =>
          have checked : countOn (oneLeaf left accept l) xs * rSize =
              countOn (oneLeaf right accept l) ys * lSize := by
            have hl : oneLeaf left accept l = (fun x => decide (left x = l)) := by
              funext x
              simp [oneLeaf, h]
            have hr : oneLeaf right accept l = (fun y => decide (right y = l)) := by
              funext y
              simp [oneLeaf, h]
            rw [hl, hr]
            exact head
          rw [checked, rest]

theorem counted_accept_covered [DecidableEq Leaf]
    (eval : W → Leaf) (accept : Leaf → Bool) (support : List Leaf) (ws : List W)
    (covered : ∀ w ∈ ws, eval w ∈ support) :
    countOn (acceptsOn eval accept support) ws = countOn (fun w => accept (eval w)) ws := by
  apply countOn_congr_on
  intro w hw
  simp [acceptsOn, covered w hw]

theorem normalized_cube_power {q n m : Nat} (hn : q ≤ n) (hm : q ≤ m) :
    2^(n-q) * 2^m = 2^(m-q) * 2^n := by
  rw [← Nat.pow_add, ← Nat.pow_add]
  congr 1
  omega

end TwoTapes.AdaptiveCube
