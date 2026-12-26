module
public import SharpSparseBases.AlgorithmMachineRawArgmaxMeaning

/-! The actual manuscript weighted score's source widths suffice for
every raw candidate and its two cross-sums; no assumed arithmetic
fit condition. The candidate token encoding is explicit. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawArgmax
open Turing
open ConditionalTM2 (Ticks)

theorem weighted_candidate_valid {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N)))
    (token:ColumnToken b N→List Bool) (x:ColumnToken b N)
    (hs:∀ s∈ss,s.length≤N) (hl:pre.length+1+ss.length≤b):
    let ts:=signedTerms b g k I marks
    let A:=signedTermWidth R C N b g k
    let U:=b*(N+4)+1
    let V:=clearedWidth ts.length A U+1
    let ds:=SelectedMultiplier.denominators ts
    let c:=sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts token x
    c.valid V ds ∧ c.guard V ds := by
  intro ts A U V ds c
  have hl':(pre++[x]).length+ss.length≤b:=by simpa using hl
  obtain ⟨hj,hp,hn⟩:=RawScoreLoop.weighted_raw_jobs_valid hN g k I marks (pre++[x]) ss hs hl'
  obtain ⟨_,hP,hN'⟩:=ScoreLoop.weighted_jobs_valid hN g k I marks (pre++[x]) ss hs hl'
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

theorem weighted_argmax_raw {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N)))
    (token:ColumnToken b N→List Bool) (xs:List (ColumnToken b N)) (L:ℕ)
    (hs:∀ s∈ss,s.length≤N) (hl:pre.length+1+ss.length≤b) (hne:AllNonempty ss)
    (hL:∀ x∈xs,(token x).length≤L):
    let ts:=signedTerms b g k I marks
    let A:=signedTermWidth R C N b g k
    let U:=b*(N+4)+1
    let V:=clearedWidth ts.length A U+1
    let ds:=SelectedMultiplier.denominators ts
    let c:=sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts token
    let cs:=xs.map c
    let best:=argmax (fun x=>evalScore ts (pre++[x]) ss) xs
    ∃ n≤price V ds L cs,Ticks (TM2.step machine) n (input V ds cs)
      (output (scan ds false none cs).1 V ds (best.map c)) := by
  intro ts A U V ds c cs best
  have hc:∀ a∈cs,a.valid V ds ∧ a.guard V ds ∧ a.token.length≤L:=by
    intro a ha
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
    exact ⟨(weighted_candidate_valid hN g k I marks pre ss token x hs hl).1,
      (weighted_candidate_valid hN g k I marks pre ss token x hs hl).2,hL x hx⟩
  obtain ⟨n,hn,ht⟩:=encoded V ds L cs hc
  have he: (scan ds false none cs).2=best.map c :=
    sourceCandidate_argmax _ _ _ _ _ _ _ _ _ _ hne
  rw [he] at ht
  exact ⟨n,hn,ht⟩

end SharpSparseBases.Algorithm.Binary.RawArgmax
