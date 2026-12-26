module

public import FairPrefixMaskInclusion

@[expose] public section

namespace FairPrefixMasks

/-- Finite subadditivity for actual accepted binary prefixes, by clipping
at each cover mask rather than adding a measure axiom. -/
theorem count_le_sum_of_finite_cover {n : Nat} (m : Mask n) (ps : List (Mask n))
    (cover : ∀ x : Nat → Bool, eval m x 0 = true →
      ∃ p ∈ ps, eval p x 0 = true) :
    count m ≤ (ps.map count).sum := by
  induction ps generalizing m with
  | nil =>
      have same : m = fill false n := by
        apply mask_ext_eval
        intro x
        rw [eval_fill]
        apply Bool.eq_false_iff.mpr
        intro yes
        obtain ⟨p, hp, _⟩ := cover x yes
        exact List.not_mem_nil hp
      rw [same]
      have empty (d : Nat) : count (fill false d) = 0 := by
        induction d with
        | zero => rfl
        | succ d ih => simp only [fill, count, ih, Nat.zero_add]
      rw [empty]
      exact Nat.zero_le _
  | cons p ps ih =>
      have part : count (agree m p) ≤ count p :=
        count_le_of_eval_inclusion _ _ (fun x hx => by
          rw [eval_agree] at hx
          exact (Bool.and_eq_true_iff.mp hx).2)
      have rest : count (remove m p) ≤ (ps.map count).sum := by
        apply ih
        intro x rem
        rw [eval_remove] at rem
        obtain ⟨inM, outP⟩ := Bool.and_eq_true_iff.mp rem
        obtain ⟨q, hq, yes⟩ := cover x inM
        rcases List.mem_cons.mp hq with same | tail
        · subst q
          simp [yes] at outP
        · exact ⟨q,tail,yes⟩
      rw [← count_cut m p]
      exact Nat.add_le_add part rest

/-- A common finite prefix depth for the actual first N cover masks. -/
def boundedCoverDepth (depth : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => n
  | N+1 => max (boundedCoverDepth depth n N) (depth N)

theorem le_boundedCoverDepth (depth : Nat → Nat) (n N : Nat) :
    n ≤ boundedCoverDepth depth n N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ N ih => exact Nat.le_trans ih (Nat.le_max_left _ _)

theorem item_le_boundedCoverDepth (depth : Nat → Nat) (n N : Nat)
    (i : Fin N) : depth i ≤ boundedCoverDepth depth n N := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
      by_cases eq : i.val = N
      · rw [eq]
        exact Nat.le_max_right _ _
      · exact Nat.le_trans (ih ⟨i.val, by have := i.isLt; omega⟩)
          (Nat.le_max_left _ _)

/-- Actual first N masks, refined to a common depth D. Multiplying the
dyadic cost by 2^D gives the sum on the right. Thus no countable cover
can gain by routing mass through incompatible finite depths. -/
theorem count_le_finite_common_depth_cost {n : Nat} (m : Mask n)
    (depth : Nat → Nat) (p : (i : Nat) → Mask (depth i)) (N : Nat)
    (cover : ∀ x : Nat → Bool, eval m x 0 = true →
      ∃ i < N, eval (p i) x 0 = true) :
    let D := boundedCoverDepth depth n N
    count m * 2^(D-n) ≤ (List.ofFn (fun i : Fin N => count (p i) * 2^(D-depth i))).sum := by
  let D := boundedCoverDepth depth n N
  let m' := liftTo (le_boundedCoverDepth depth n N) m
  let p' := fun i : Fin N => liftTo (item_le_boundedCoverDepth depth n N i) (p i)
  have bounded := count_le_sum_of_finite_cover m' (List.ofFn p') (by
    intro x hit
    change eval (liftTo (le_boundedCoverDepth depth n N) m) x 0 = true at hit
    rw [eval_liftTo] at hit
    obtain ⟨i, hi, yes⟩ := cover x hit
    let idx : Fin N := ⟨i,hi⟩
    refine ⟨p' idx, List.mem_ofFn.mpr ⟨idx,rfl⟩,?_⟩
    change eval (liftTo (item_le_boundedCoverDepth depth n N idx) (p idx)) x 0 = true
    rw [eval_liftTo]
    exact yes)
  change count (liftTo (le_boundedCoverDepth depth n N) m) ≤ ((List.ofFn p').map count).sum at bounded
  rw [count_liftTo,List.map_ofFn] at bounded
  have same : (fun i : Fin N => count (p' i)) =
      (fun i : Fin N => count (p i) * 2^(D-depth i)) := by
    funext i
    exact count_liftTo (item_le_boundedCoverDepth depth n N i) (p i)
  change count m * 2^(D-n) ≤ (List.ofFn (fun i : Fin N => count (p' i))).sum at bounded
  rw [same] at bounded
  exact bounded

end FairPrefixMasks
