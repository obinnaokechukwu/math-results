module
public import SharpSparseBases.AlgorithmMachineTwoCompletionNow

/-! Source equivalence: the recursive backwards minimum of directComplete
is the forward earliest minimum over literal completion masks. Unit
physical popcount equals exact source cost. Empty residual at positive
fuel returns current; fuel zero still records the source union finish. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoCompletionCompare
open SharpSparseBases.Algorithm
open TwoDirectFeedback
variable {N r:ℕ}
def mask (B:TwoBox N N):List Bool:=Recount.sourceRow (order N) B
theorem mask_cost (B:TwoBox N N):
    (ResidualUnary.ones (mask B):ℚ)=twoCost B:=by
  rw [mask,source_payload,twoCost_eq]
  change (((Bitmap.mask B.rows++Bitmap.mask B.last).count true:ℕ):ℚ)=_
  rw [List.count_append]
  change ((MaskCount.ones (Bitmap.mask B.rows)+MaskCount.ones (Bitmap.mask B.last):ℕ):ℚ)=_
  simp [MaskCount.ones_mask]
def minBox (a b:TwoBox N N):TwoBox N N:=if twoCost a≤twoCost b then a else b
theorem choose_mask (valid:Bool) (a b:TwoBox N N):
    choose valid (mask a) (mask b)=mask (if valid then minBox a b else b):=by
  have h:ResidualUnary.ones (mask a)≤ResidualUnary.ones (mask b) ↔ twoCost a≤twoCost b:=by
    rw [←mask_cost a,←mask_cost b]
    exact_mod_cast (show ResidualUnary.ones (mask a)≤ResidualUnary.ones (mask b) ↔
      ResidualUnary.ones (mask a)≤ResidualUnary.ones (mask b) from Iff.rfl)
  cases valid <;> simp [choose,minBox,h]
  split <;> rfl
theorem min_assoc (a b c:TwoBox N N):minBox (minBox a b) c=minBox a (minBox b c):=by
  unfold minBox
  by_cases h1:twoCost a≤twoCost b <;> by_cases h2:twoCost b≤twoCost c
  · simp [h1,h2,h1.trans h2]
  · by_cases h3:twoCost a≤twoCost c <;> simp [h1,h2,h3]
  · simp [h1,h2]
  · have h3:¬twoCost a≤twoCost c:=not_le.mpr ((lt_of_not_ge h2).trans (lt_of_not_ge h1))
    simp [h1,h2,h3]
def forwardCompletions (T:TwoTable N r N) (x:Fin N) : ℕ→Finset (Fin r)→TwoBox N N→List (TwoBox N N)
  | 0,S,cur=>[unionGridBox cur (directFinish T x S)]
  | n+1,S,cur=>
    let now:=unionGridBox cur (directFinish T x S)
    if S=∅ then [cur] else
      match bestTrial S (directResidualTrials T x S) with
      | none=>[now]
      | some t=>now::forwardCompletions T x n (S\t.marks) (unionGridBox cur t.box)
theorem completions_nonempty (T:TwoTable N r N) (x:Fin N) (n:ℕ) (S:Finset (Fin r)) (cur:TwoBox N N):
    forwardCompletions T x n S cur≠[]:=by
  cases n
  · simp [forwardCompletions]
  · simp only [forwardCompletions]
    split
    · simp
    · split <;> simp
theorem fold_min_assoc (a b:TwoBox N N) (xs:List (TwoBox N N)):
    xs.foldl minBox (minBox a b)=minBox a (xs.foldl minBox b):=by
  induction xs generalizing b with
  | nil=>rfl
  | cons c cs ih=>
    simp only [List.foldl_cons]
    rw [min_assoc,ih]
theorem complete_fold (T:TwoTable N r N) (x:Fin N) (n:ℕ) (S:Finset (Fin r)) (cur b:TwoBox N N):
    (forwardCompletions T x n S cur).foldl minBox b=minBox b (directComplete T x n S cur):=by
  induction n generalizing S cur b with
  | zero=>rfl
  | succ n ih=>
    by_cases he:S=∅
    · simp [forwardCompletions,directComplete,he]
    · cases hs:bestTrial S (directResidualTrials T x S) with
      | none=>simp [forwardCompletions,directComplete,he,hs]
      | some t=>
        simp only [forwardCompletions,directComplete,he,ite_false,hs,List.foldl_cons]
        rw [ih,min_assoc]
        rfl
theorem complete_earliest (T:TwoTable N r N) (x:Fin N) (n:ℕ) (S:Finset (Fin r)) (cur a:TwoBox N N)
    (xs:List (TwoBox N N)) (h:forwardCompletions T x n S cur=a::xs):
    xs.foldl minBox a=directComplete T x n S cur:=by
  cases n with
  | zero=>
    simp [forwardCompletions] at h
    obtain ⟨rfl,rfl⟩:=h
    rfl
  | succ n=>
    by_cases he:S=∅
    · simp [forwardCompletions,he] at h
      obtain ⟨rfl,rfl⟩:=h
      simp [directComplete,he]
    · cases hs:bestTrial S (directResidualTrials T x S) with
      | none=>
        simp [forwardCompletions,he,hs] at h
        obtain ⟨rfl,rfl⟩:=h
        simp [directComplete,he,hs]
      | some t=>
        simp only [forwardCompletions,he,ite_false,hs,List.cons.injEq] at h
        obtain ⟨rfl,rfl⟩:=h
        rw [complete_fold]
        simp [directComplete,he,hs,minBox]
end SharpSparseBases.Algorithm.Binary.TwoCompletionCompare
