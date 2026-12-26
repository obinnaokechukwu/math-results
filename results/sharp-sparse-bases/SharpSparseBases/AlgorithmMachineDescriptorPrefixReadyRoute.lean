module
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixInputRoute
public import SharpSparseBases.AlgorithmMachineDescriptorFamiliesClock
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPrefixInput
open SharpSparseBases.Algorithm
open Turing CountedStackCompiler
open DescriptorAllCandidates DescriptorCandidateCycle DescriptorCanonicalRanks DescriptorDataBound
open DescriptorInitialPair (countJ)
abbrev PBank:=DescriptorPrefixRepeat.Bank
def selectorRoute (b:PrefixSelect.Bank):Source:=
  if b=.argmax .zero then .shared .zeroV else
  if b=.argmax (.raw (.inl RawScoreLoop.denominatorBank)) then .den else empty
def readyRoute:PBank→Source
 | .inl (.core (.gen b))=>oldRoute b
 | .inl (.core .prefix)=>.shared .sentinel
 | .inl (.core .index)=>.idx
 | .inl .rank=>.shared (.dim 2)
 | .inl .out=>.shared .sentinel
 | .inl _=>empty
 | .inr b=>selectorRoute b
theorem selector_exact {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q) (b:PrefixSelect.Bank):
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let ds:=List.replicate (RawArgmax.termCount R C N B) 1
    source I marks y c g k hR hP hK (selectorRoute b)=DescriptorPrefixStep.ready V ds b:=by
  intro V ds
  cases b with
  | pre=>rfl
  | temp=>rfl
  | argmax b=>
    cases b with
    | zero=>simp [selectorRoute,source,DescriptorInitialPair.sourceWords,DescriptorPrefixStep.ready,DescriptorPrefixStep.parked,
        PrefixSelect.input,PrefixCommit.owners,RawArgmax.input,RawArgmax.active,RawArgmax.owners,OnesWire.bits_zero_word,V,PrefixSelect.integerCandidateWidth,RawScoreLoop.initialWidth,DescriptorPrefixStep.stream,RawArgmax.streamBank]
    | raw b=>
      cases b with
      | inl b=>
        by_cases h:b=RawScoreLoop.denominatorBank
        · subst b;rfl
        · simp [selectorRoute,source,empty,DescriptorInitialPair.sourceWords,DescriptorPrefixStep.ready,DescriptorPrefixStep.parked,
            PrefixSelect.input,PrefixCommit.owners,RawArgmax.input,RawArgmax.active,RawArgmax.owners,RawScoreLoop.owners,DescriptorPrefixStep.stream,h]
      | inr b=>cases b <;> rename_i b <;> cases b <;> rfl
    | cmp b=>cases b <;> first | rfl | (rename_i op;cases op <;> rfl)
    | token b=>cases b <;> rfl
    | _=>rfl
theorem readyRoute_exact {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q):
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let ds:=List.replicate (RawArgmax.termCount R C N B) 1
    let ix:=(hits R hR).length+(penalties R B N hP).length+(pairs R C hK).length-1
    ∀ b,source I marks y c g k hR hP hK (readyRoute b)=
      DescriptorPrefixRepeat.entry (old I marks y c g k hR hP hK) (PrefixRankAppend.wire []) (List.replicate ix false) V N ds b:=by
  intro V ds ix b
  cases b with
  | inr b=>exact selector_exact I marks y c g k hR hP hK b
  | inl b=>cases b with
    | core b=>cases b <;> rfl
    | _=>rfl
theorem old_bound {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (a:Fin N) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q) (hB:0<B)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    Bounded (old I marks y c g k hR hP hK) (contextP X):=by
  intro b
  by_cases hb:DescriptorCandidateRearm.keep b=true
  · have hf:=frame_exact I marks y c g k hR hP hK hB
    rw [hf a b hb]
    exact DescriptorFamilies.context_input_bound X k _ _ I marks y c ([]++[xAt [] hB a])
      (PrefixSelect.integerCandidateWidth R C N B g k) 0 (DescriptorFamilies.context_dims R C N B g k X hRX hCX hNX hX)
      (by simp;omega) (Nat.zero_le X) b
  · have he:DescriptorCandidateRearm.keep b=false:=Bool.eq_false_iff.mpr hb
    change (source I marks y c g k hR hP hK (oldRoute b)).length≤_
    simp [oldRoute,he,empty,source,DescriptorInitialPair.sourceWords]
end SharpSparseBases.Algorithm.Binary.DescriptorPrefixInput
