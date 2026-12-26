module

public import FairRationalCutSequentialCaratheodory

@[expose] public section

namespace FairPrefixMasks

private def pushWord {n : Nat} (head : Bool) (tail : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cases head tail

private theorem pushWord_rebuild {n : Nat} (w : Fin (n+1) → Bool) :
    pushWord (w 0) (fun j => w j.succ) = w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [pushWord, Fin.cases_zero]
  · simp only [pushWord, Fin.cases_succ]

/-- A finite exhaustive list of literal Boolean words; no independence
or probability assumptions are used to get support coverage. -/
def maskWordList : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (maskWordList n).flatMap (fun w => [Fin.cases false w, Fin.cases true w])

theorem maskWordList_complete (n : Nat) (w : Fin n → Bool) : w ∈ maskWordList n := by
  induction n with
  | zero =>
    have h : w = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
    exact List.mem_singleton.mpr h
  | succ n ih =>
    unfold maskWordList
    let rest := fun j : Fin n => w j.succ
    apply List.mem_flatMap.mpr
    refine ⟨rest, ih rest, ?_⟩
    have rebuild : pushWord (w 0) rest = w := pushWord_rebuild w
    have inside : pushWord (w 0) rest ∈ [pushWord false rest, pushWord true rest] := by
      cases w 0 <;> simp
    exact rebuild ▸ inside

private def maskWordPiece {n : Nat} (m : Mask n) (i : Nat) : CutStream → Prop :=
  match (maskWordList n)[i]? with
  | none => fun _ => False
  | some w =>
    if eval m (maskWordZeroComplete w) 0 = true then
      maskEventPred (prefixMask (maskWordZeroComplete w) n 0)
    else fun _ => False

private theorem maskWordPiece_measurable {n : Nat} (m : Mask n) (i : Nat) :
    PurePrefixMeasurable (maskWordPiece m i) := by
  unfold maskWordPiece
  cases h : (maskWordList n)[i]? with
  | none => exact PurePrefixMeasurable.empty
  | some w =>
    change PurePrefixMeasurable (if eval m (maskWordZeroComplete w) 0 = true then
      maskEventPred (prefixMask (maskWordZeroComplete w) n 0) else (fun _ => False))
    by_cases hit : eval m (maskWordZeroComplete w) 0 = true
    · rw [ite_eq_left hit]
      exact PurePrefixMeasurable.prefix (maskWordZeroComplete w) n
    · rw [ite_eq_right hit]
      exact PurePrefixMeasurable.empty

theorem purePrefixMeasurable_mask {n : Nat} (m : Mask n) :
    PurePrefixMeasurable (maskEventPred m) := by
  have union : maskEventPred m = (fun x => ∃ i, maskWordPiece m i x) := by
    funext x
    apply propext
    constructor
    · intro hx
      obtain ⟨w, yes, hit⟩ := (maskEventPred_finite_union m x).mp hx
      obtain ⟨i,hi,eq⟩ := List.getElem_of_mem (maskWordList_complete n w)
      have at_i : (maskWordList n)[i]? = some w := List.getElem?_eq_some_iff.mpr ⟨hi,eq⟩
      refine ⟨i,?_⟩
      rw [maskWordPiece,at_i]
      change (if eval m (maskWordZeroComplete w) 0 = true then
        maskEventPred (prefixMask (maskWordZeroComplete w) n 0) else (fun _ => False)) x
      have good : eval m (maskWordZeroComplete w) 0 = true := hit
      rw [ite_eq_left good]
      apply (maskEventPred_prefix (maskWordZeroComplete w) x).mpr
      intro j hj
      exact (yes ⟨j,hj⟩).trans (maskWordZeroComplete_on w j hj).symm
    · rintro ⟨i,hit⟩
      unfold maskWordPiece at hit
      cases at_i : (maskWordList n)[i]? with
      | none =>
        rw [at_i] at hit
        change False at hit
        exact False.elim hit
      | some w =>
        rw [at_i] at hit
        change (if eval m (maskWordZeroComplete w) 0 = true then
          maskEventPred (prefixMask (maskWordZeroComplete w) n 0) else (fun _ => False)) x at hit
        by_cases good : eval m (maskWordZeroComplete w) 0 = true
        · rw [ite_eq_left good] at hit
          have agrees := (maskEventPred_prefix (maskWordZeroComplete w) x).mp hit
          exact (maskEventPred_finite_union m x).mpr
            ⟨w, fun j => (agrees j.val j.isLt).trans (maskWordZeroComplete_on w j.val j.isLt), good⟩
        · rw [ite_eq_right good] at hit
          exact False.elim hit
  rw [union]
  exact PurePrefixMeasurable.countableUnion _ (maskWordPiece_measurable m)

theorem purePrefixFair_mask_exact {n : Nat} (m : Mask n) :
    PurePrefixMeasurable (maskEventPred m) ∧
      rationalMaskOuterCost (maskEventPred m) = ratMaskWeightCut m :=
  ⟨purePrefixMeasurable_mask m, rationalMaskOuterCost_mask m⟩

end FairPrefixMasks
