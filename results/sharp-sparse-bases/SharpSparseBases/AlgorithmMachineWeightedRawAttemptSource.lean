module
public import SharpSparseBases.AlgorithmMachineWeightedRawAttempt
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedRawAttempt
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open SharpSparseBases.Algorithm WeightedGreedy
open DescriptorCanonicalRanks DescriptorCandidateCycle
open DescriptorInitialPair (sourceWords priceJ priceK)
open WeightedGreedyRoute (greedyBound)
variable {R C N B d:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
variable {b:Fin d→ℕ} {F:Finset (GridCell (Fin R) (Fin N) Z)} {draw:GridDraw Z b}
theorem encoded_source (X:ℕ) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F draw)
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d':Fin N) (g k t:ℕ) (hg:0<g) (hk:0<k)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d'.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X)
    (order:∀i,List (Z i)) (costMid:Fin d→ℚ) (costLast:ℚ) (out:List Bool):
    let I:=GridRowColumns G
    let marks:=gridMarks E G
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let wI:=sourceWords I marks y c g k hR hP hK
    let wP:=DescriptorPrefixInput.source I marks y c g k hR hP hK
    let U:=outputP X
    let mid:=GreedyBox.middleMask order (fun i=>Finset.univ.image (draw i))
    let clock:=WeightedTrialInventory.price R C N B g k+
      (DescriptorInitialPair.fanPrice wI+priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+
      20*V^2+18*V+14+(4*V+11+DescriptorPrefixInput.fanPrice wP+B*DescriptorPrefixRepeat.roundP X U)+1+
      greedyBound R C N B t mid.length+2+3*(R+mid.length+N)+8)+1
    let trial:=checkedCandidate E G (Nat.zero_lt_of_lt a.isLt) B g k t costMid costLast
    let result:=match trial with
      | none=>out
      | some a=>true::FieldParse.wire (Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)++out
    ∃ n≤clock,∃ s:WeightedRawAttempt.Bank→List Bool,
      Ticks (TM2.step (machine g k)) n
        (input R C N B g k t (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks) mid out)
        (cfg none none s) ∧ s .out=result:=by
  intro I marks V wI wP U mid clock trial result
  let di:=DenseRowRead.dense I
  let dm:=DenseRowRead.markedDense I marks
  let dy:=CellMarkPenalty.table marks
  let z:=(WeightedTrialPrefix.input wI (wP .remaining) (wP .idx) (wP .den)).stk
  let s:=(WeightedTrialInventory.output R C N B g k di dm dy).stk
  have h1:=inventory_run R C N B g k t di dm dy mid out (Nat.zero_lt_of_lt y.isLt)
  have hView:=WeightedTrialInventory.trial_view I marks y c g k hy hc hR hP hK
  obtain ⟨n,hn,u,hu⟩:=WeightedTrialQueue.encoded_source X E G y c i j a d' g k t hg hk
    hy hc hi hj ha hd hR hP hK hRX hCX hNX hX order costMid costLast out
  obtain ⟨w,hw,hout⟩:=queue_run g k s z (List.replicate t false) mid out result u n hView hu
  change n≤DescriptorInitialPair.fanPrice wI+priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+
      20*V^2+18*V+14+(4*V+11+DescriptorPrefixInput.fanPrice wP+B*DescriptorPrefixRepeat.roundP X U)+1+
      greedyBound R C N B t mid.length+2+3*(R+mid.length+N)+8 at hn
  exact ⟨WeightedTrialInventory.price R C N B g k+(n+1),by unfold clock;omega,w,ticks_join h1 hw,hout⟩
end SharpSparseBases.Algorithm.Binary.WeightedRawAttempt
