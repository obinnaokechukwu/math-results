module

public import FairPrefixMaskRep
public import AdaptiveInitCubeMaskSemantics

@[expose] public section

namespace FairPrefixMasks

open TwoTapes.AdaptiveCube

/-- The genuine list reader uses the earlier bit at the beginning and
underflows only after the actual word has been exhausted. -/
private theorem original_readAt_cons_eq_prepend (bit : Bool) (w : List Bool) :
    readAt (bit :: w) = prependBit bit (readAt w) := by
  funext j
  cases j <;> rfl

/-- Binary-mask leaf count is exactly the count of accepted words in
the original finite cube, using its literal chronological list reader. -/
theorem count_eq_original_word_filter {n : Nat} (m : Mask n) :
    count m = ((words n).filter (fun w => eval m (readAt w) 0)).length := by
  induction m with
  | leaf bit => cases bit <;> rfl
  | @fork n l r ihl ihr =>
      have leftTest : (fun w : List Bool => eval (.fork l r) (readAt (false :: w)) 0) =
          (fun w => eval l (readAt w) 0) := by
        funext w
        rw [original_readAt_cons_eq_prepend, eval_fork_prepend_false]
      have rightTest : (fun w : List Bool => eval (.fork l r) (readAt (true :: w)) 0) =
          (fun w => eval r (readAt w) 0) := by
        funext w
        rw [original_readAt_cons_eq_prepend, eval_fork_prepend_true]
      change count l + count r =
        ((words (n+1)).filter (fun w => eval (.fork l r) (readAt w) 0)).length
      rw [ihl, ihr]
      simp only [words, List.filter_append, List.filter_map, List.length_append,
        List.length_map]
      change ((words n).filter (fun w => eval l (readAt w) 0)).length +
          ((words n).filter (fun w => eval r (readAt w) 0)).length =
        ((words n).filter (fun w => eval (.fork l r) (readAt (false :: w)) 0)).length +
          ((words n).filter (fun w => eval (.fork l r) (readAt (true :: w)) 0)).length
      rw [leftTest, rightTest]

end FairPrefixMasks
