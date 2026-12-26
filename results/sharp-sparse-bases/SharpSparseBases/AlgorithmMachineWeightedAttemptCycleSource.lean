module
public import SharpSparseBases.AlgorithmMachineWeightedAttemptCycle
public import SharpSparseBases.AlgorithmMachineWeightedRawAttemptTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedAttemptCycle
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open SharpSparseBases.Algorithm WeightedGreedy
def staticP (X M:ℕ):ℕ:=X^3+X^2+X+M
def copyP (X M:ℕ):ℕ:=8*(2*staticP X M+4)+2
def cycleP (X t M L:ℕ):ℕ:=4*(2*X+t)+14+(2*X+t)+6+copyP X M+
  WeightedRawAttemptRearm.price (WeightedRawAttempt.inputP X t M L) (WeightedRawAttempt.priceP X t M) 6
theorem parse_price (l k t:ℕ):RawHeader.costFrom (tripleFields l k t) 0+2=4*(l+k+t)+14:=by
  simp [RawHeader.costFrom,RawHeader.pending,tripleFields,List.ofFn_succ]
  omega
theorem copy_bound {R C N:ℕ} (X g:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)) (mid:List Bool)
    (hR:R≤X) (hC:C≤X) (hN:N≤X) (hg:g≤X):
    let src:=WeightedAttemptCopy.raw R C N g (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks) mid
    LocalRouteCopy.priceFrom id 0 src+1≤copyP X mid.length:=by
  intro src
  have hI:R*N≤X^2:=by rw [pow_two];exact Nat.mul_le_mul hR hN
  have hM:R*C*N≤X^3:=by rw [pow_succ,pow_two];exact Nat.mul_le_mul (Nat.mul_le_mul hR hC) hN
  have hY:R*N*C≤X^3:=by rw [pow_succ,pow_two];exact Nat.mul_le_mul (Nat.mul_le_mul hR hN) hC
  have h:∀ j,(src j).length≤staticP X mid.length:=by
    intro j
    fin_cases j <;> simp [src,WeightedAttemptCopy.raw,DescriptorDataBound.dense_length,DescriptorDataBound.marked_length,DescriptorDataBound.ymarked_length,staticP] <;> omega
  have e:=DescriptorTupleEmit.fanout_bound id (0:Fin 8) src (staticP X mid.length) h
  change LocalRouteCopy.priceFrom id 0 src≤8*(2*staticP X mid.length+4)+1 at e
  unfold copyP;omega
theorem source_cycle {R C N B d:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
    {b:Fin d→ℕ} {F:Finset (GridCell (Fin R) (Fin N) Z)} {draw:GridDraw Z b}
    (X:ℕ) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F draw)
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d':Fin N) (g k t:ℕ) (hg:0<g) (hk:0<k)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d'.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X)
    (order:∀i,List (Z i)) (costMid:Fin d→ℚ) (costLast:ℚ) (out tail:List Bool):
    let I:=GridRowColumns G
    let marks:=gridMarks E G
    let mid:=GreedyBox.middleMask order (fun i=>Finset.univ.image (draw i))
    let src:=WeightedAttemptCopy.raw R C N g (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks) mid
    let trial:=checkedCandidate E G (Nat.zero_lt_of_lt a.isLt) B g k t costMid costLast
    let result:=match trial with
      | none=>out
      | some a=>true::FieldParse.wire (Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)++out
    ∃ n≤cycleP X t mid.length out.length,Ticks (TM2.step machine) n
      (state (some .next) none (WeightedRawAttemptRearm.parked out) src (ThresholdTriples.record B k t++tail) (fun _=>[]))
      (state (some .next) none (WeightedRawAttemptRearm.parked result) src tail (fun _=>[])):=by
  intro I marks mid src trial result
  let di:=DenseRowRead.dense I
  let dm:=DenseRowRead.markedDense I marks
  let dy:=CellMarkPenalty.table marks
  let raw:=WeightedRawAttempt.input R C N B g k t di dm dy mid out
  obtain ⟨n,hn,z,h,hout⟩:=WeightedRawAttempt.encoded_source X E G y c i j a d' g k t hg hk
    hy hc hi hj ha hd hR hP hK hRX hCX hNX hX order costMid costLast out
  have hprice:=WeightedRawAttempt.source_clock_bound X I marks y c g k t mid.length hy hc hR hP hK hRX hCX hNX hX
  have hn':n≤WeightedRawAttempt.priceP X t mid.length:=hn.trans hprice
  have hL:=WeightedRawAttempt.source_input_bound (B:=B) X g k t I marks mid out (Nat.zero_lt_of_lt y.isLt) hRX hCX hNX hX
  rw [WeightedRawAttempt.positive_machine g k hg hk] at h
  obtain ⟨m,hm,hrearm⟩:=WeightedRawAttemptRearm.encoded raw (WeightedRawAttempt.cfg none none z) (.inventory .seed)
     n (WeightedRawAttempt.inputP X t mid.length out.length) 6 rfl rfl rfl h hL (WeightedRawAttempt.stack_calls 1 1)
  have hr':Ticks (TM2.step WeightedRawAttemptRearm.machine) m
      (WeightedRawAttemptRearm.cfg (some (.run (.inventory .seed))) none raw.stk)
      (WeightedRawAttemptRearm.cfg none none (WeightedRawAttemptRearm.parked result)):=by
    change Ticks (TM2.step WeightedRawAttemptRearm.machine) m
      (WeightedRawAttemptRearm.cfg (some (.run (.inventory .seed))) none raw.stk)
      (WeightedRawAttemptRearm.cfg none none (WeightedRawAttemptRearm.parked (z .out))) at hrearm
    change z .out=result at hout
    rw [hout] at hrearm;exact hrearm
  have h1:=parse_run (WeightedRawAttemptRearm.parked out) src tail B k t
  have h2:=normalize_all src tail out B k t
  have h3:=copy_run R C N B g k t di dm dy mid out tail
  have h4:=attempt_run raw.stk src tail result m hr'
  have hB:B≤X:=by unfold RawArgmax.integerScalar at hX;omega
  have hkX:k≤X:=by unfold RawArgmax.integerScalar at hX;omega
  have hgX:g≤X:=(WeightedTrialPrefix.scalar_bounds (Nat.zero_lt_of_lt y.isLt) hX).2.1
  have hcopy:=copy_bound X g I marks mid hRX hCX hNX hgX
  have hpm:WeightedRawAttemptRearm.price (WeightedRawAttempt.inputP X t mid.length out.length) n 6≤
      WeightedRawAttemptRearm.price (WeightedRawAttempt.inputP X t mid.length out.length) (WeightedRawAttempt.priceP X t mid.length) 6:=by
    unfold WeightedRawAttemptRearm.price;gcongr
  have hParse:=parse_price B k t
  refine ⟨(RawHeader.costFrom (tripleFields B k t) 0+2+(B+k+t+6)+(LocalRouteCopy.priceFrom id 0 src+1))+m,?_,
    ticks_join (ticks_join (ticks_join h1 h2) h3) h4⟩
  unfold cycleP
  rw [hParse]
  change LocalRouteCopy.priceFrom id 0 src+1≤copyP X mid.length at hcopy
  omega
end SharpSparseBases.Algorithm.Binary.WeightedAttemptCycle
