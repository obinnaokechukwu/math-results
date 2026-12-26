module
public import SharpSparseBases.AlgorithmMachineIntegerRawCandidate
public import SharpSparseBases.AlgorithmMachinePrefixControllerSource
import Mathlib.Tactic

/-! Actual integer-scaled source first maximum and physical prefix commit.
The literal source candidate packet ABI is the same, but the common
denominator table consists only of one words. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PrefixSelect
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
def integerCandidateWidth (R C N b g k:ℕ):ℕ:=
  clearedWidth (RawArgmax.termCount R C N b) (RawScoreLoop.integerWidth R C N b g k) (b*(N+4)+1)+1
theorem integer_step_one_tape {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N))) (xs:List (ColumnToken b N))
    (hs:∀ s∈ss,s.length≤N) (hl:pre.length+1+ss.length≤b)
    (hne:AllNonempty ss) (hx:xs≠[]):
    let ts:=WeightedIntegerScore.terms b g k I marks
    let V:=integerCandidateWidth R C N b g k
    let ds:=List.replicate (RawArgmax.termCount R C N b) 1
    let c:=RawArgmax.sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts rankToken
    let cs:=xs.map c
    ∃ x,argmax (fun x=>evalScore (signedTerms b g k I marks) (pre++[x]) ss) xs=some x ∧
      ∃ z:TapeCfg Alphabet Phase Register,∃ t≤clock V ds N cs (ranks pre) x.2.val,
        TrCfg (output (RawArgmax.scan ds false none cs).1 V ds (ranks (pre++[x]))) z ∧
        Ticks (TM1.step (tr machine)) t (packedTape (inputLength V ds cs (ranks pre)) (input V ds cs (ranks pre))) z := by
  intro ts V ds c cs
  have hlen:ts.length=RawArgmax.termCount R C N b:=RawScoreLoop.integer_terms_length hN g k I marks
  have he:SelectedMultiplier.denominators ts=ds:=by rw [RawScoreLoop.integer_denominators,hlen]
  have hv:clearedWidth ts.length (RawScoreLoop.integerWidth R C N b g k) (b*(N+4)+1)+1=V:=by rw [hlen];rfl
  have hc:∀ a∈cs,a.valid V ds ∧ a.guard V ds ∧ a.token.length≤N:=by
    intro a ha
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
    have h:=RawArgmax.integer_candidate_valid hN g k I marks pre ss rankToken x hs hl
    dsimp only at h
    rw [hv,he] at h
    exact ⟨h.1,h.2,by change (List.replicate x.2.val false).length≤N;simp⟩
  obtain ⟨x,hx⟩:=argmax_some (fun x=>evalScore (signedTerms b g k I marks) (pre++[x]) ss) hx
  have hb:(RawArgmax.scan ds false none cs).2=some (c x):=by
    have h:=RawArgmax.integer_sourceCandidate_argmax hN g k I marks pre ss rankToken xs hne
    dsimp only at h
    rw [hv,he,hx] at h
    exact h
  obtain ⟨z,t,ht,hR,hS⟩:=encoded_one_tape V ds N cs (ranks pre) (c x) x.2.val hc hb rfl
  refine ⟨x,hx,z,t,ht,?_,hS⟩
  simpa [ranks] using hR
end SharpSparseBases.Algorithm.Binary.PrefixSelect
