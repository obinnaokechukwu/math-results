module
public import SharpSparseBases.AlgorithmMachineIntegerRawScore
import Mathlib.Tactic

/-! The literal denominator-one score uses the manuscript's exact
positive scale, hence identical stable first maximum. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawArgmax
open Turing
open ConditionalTM2 (Ticks)
theorem integer_candidate_valid {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N)))
    (token:ColumnToken b N→List Bool) (x:ColumnToken b N)
    (hs:∀ s∈ss,s.length≤N) (hl:pre.length+1+ss.length≤b):
    let ts:=WeightedIntegerScore.terms b g k I marks
    let A:=RawScoreLoop.integerWidth R C N b g k
    let U:=b*(N+4)+1
    let V:=clearedWidth ts.length A U+1
    let ds:=SelectedMultiplier.denominators ts
    let c:=sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts token x
    c.valid V ds ∧ c.guard V ds := by
  intro ts A U V ds c
  have hl':(pre++[x]).length+ss.length≤b:=by simpa using hl
  obtain ⟨hj,hP,hN'⟩:=RawScoreLoop.integer_raw_jobs_valid hN g k I marks (pre++[x]) ss hs hl'
  have hV:2^(clearedWidth ts.length A U)<2^V:=Nat.pow_lt_pow_right (by decide) (by unfold V;omega)
  have hp:=hP.trans hV
  have hn:=hN'.trans hV
  have hpos:c.pos ds=(scoreParts (clearedTerms ts) (pre++[x]) ss).1:=
    RawScoreLoop.sourceJobs_pos _ _ _ _ _ _ _ _
  have hneg:c.neg ds=(scoreParts (clearedTerms ts) (pre++[x]) ss).2:=
    RawScoreLoop.sourceJobs_neg _ _ _ _ _ _ _ _
  refine ⟨⟨hj,by rw [hpos];exact hp,by rw [hneg];exact hn⟩,?_⟩
  unfold Candidate.guard
  rw [hpos,hneg]
  change 2*(scoreParts (clearedTerms ts) (pre++[x]) ss).1<2^(clearedWidth ts.length A U+1) ∧
    2*(scoreParts (clearedTerms ts) (pre++[x]) ss).2<2^(clearedWidth ts.length A U+1)
  rw [pow_succ]
  change (scoreParts (clearedTerms ts) (pre++[x]) ss).1<2^(clearedWidth ts.length A U) at hP
  change (scoreParts (clearedTerms ts) (pre++[x]) ss).2<2^(clearedWidth ts.length A U) at hN'
  constructor <;> omega


theorem integer_sourceCandidate_argmax {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N)))
    (token:ColumnToken b N→List Bool) (xs:List (ColumnToken b N)) (hne:AllNonempty ss):
    let ts:=WeightedIntegerScore.terms b g k I marks
    let A:=RawScoreLoop.integerWidth R C N b g k
    let U:=b*(N+4)+1
    let V:=clearedWidth ts.length A U+1
    let ds:=SelectedMultiplier.denominators ts
    let c:=sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts token
    (scan ds false none (xs.map c)).2=
      (argmax (fun x=>evalScore (signedTerms b g k I marks) (pre++[x]) ss) xs).map c := by
  intro ts A U V ds c
  rw [scan_argmax]
  exact argmax_map_order _ _ c (fun x y=>
    (sourceCandidate_order _ _ _ _ _ _ _ _ _ x y hne).trans
      (WeightedIntegerScore.score_order b g k I marks hN (pre++[x]) (pre++[y]) ss)) xs

end SharpSparseBases.Algorithm.Binary.RawArgmax
