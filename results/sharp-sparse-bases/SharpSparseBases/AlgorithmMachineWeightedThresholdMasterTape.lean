module
public import SharpSparseBases.AlgorithmMachineWeightedThresholdMasterSource
public import SharpSparseBases.AlgorithmMachineWeightedRawAttemptTape
public import SharpSparseBases.AlgorithmMachineSingletonTape
public import SharpSparseBases.AlgorithmMachineWeightedWidthMajorant
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
open Turing Turing.TM2to1 CountedStackCompiler StackLinker ConditionalTM2
open CountedTapeShuttle (TapeCfg)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000
namespace ThresholdTriples
deriving instance Fintype for Phase
end ThresholdTriples
namespace WeightedRawAttemptRearm
deriving instance Fintype for Phase
theorem stack_calls (p:Phase):stackCalls (machine p)≤6:=by
  cases p with
  | run p=>rw [machine,relocate_calls];exact WeightedRawAttempt.stack_calls 1 1 p
  | clear p=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls _ p).trans (by decide)
  | done=>simp [machine,stackCalls]
end WeightedRawAttemptRearm
namespace WeightedAttemptCycle
deriving instance Fintype for Phase
theorem stack_calls (p:Phase):stackCalls (machine p)≤6:=by
  cases p with
  | parse p=>rw [machine,relocate_calls];exact (RawHeader.stack_calls p).trans (by decide)
  | normalize i p=>rw [machine,relocate_calls];exact (UnaryFalseMove.stack_calls p).trans (by decide)
  | copy p=>rw [machine,relocate_calls];exact (FiniteFanout.calls _ _ _ p).trans (by decide)
  | attempt p=>rw [machine,relocate_calls];exact WeightedRawAttemptRearm.stack_calls p
  | _=>simp [machine,stackCalls]
end WeightedAttemptCycle
namespace WeightedThresholdMaster
deriving instance Fintype for Bank
deriving instance Fintype for Phase
instance:Inhabited Phase:=⟨.done⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤6:=by
  cases p with
  | triples p=>rw [machine,relocate_calls];exact (ThresholdTriples.stack_calls p).trans (by decide)
  | convert p=>rw [machine,relocate_calls];exact (UnaryFalseMove.stack_calls p).trans (by decide)
  | cycle p=>rw [machine,relocate_calls];exact WeightedAttemptCycle.stack_calls p
  | reverse p=>rw [machine,relocate_calls];exact (ReverseFieldQueue.stack_calls p).trans (by decide)
  | done=>simp [machine,stackCalls]
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=SingletonTape.finite_support _
theorem ordinary_run (a b:Cfg) (L t T:ℕ)
    (hL:Bounded a.stk L) (ht:t≤T) (h:Ticks (TM2.step machine) t a b):
    ∃ z:TapeCfg Alphabet Phase Register,∃ n≤SingletonTape.ordinaryClock L T 6,TrCfg b z ∧
      Ticks (TM1.step (tr machine)) n (packedTape L a) z:=
  SingletonTape.translated _ _ _ _ _ _ _ hL ht stack_calls h
open WeightedAttemptCycle (recBound cycleP)
def scalarP (U:ℕ):ℕ:=WeightedWidthMajorant.scale U
theorem scale_ge (U:ℕ):U≤scalarP U:=by unfold scalarP WeightedWidthMajorant.scale RawArgmax.integerScalar;omega
theorem scalar_bound {R C N r g U:ℕ} (hR:R≤U) (hC:C≤U) (hN:N≤U) (hr:r≤U) (hg:g≤r):
    ∀l k,0<l→l≤r→0<k→k≤r→RawArgmax.integerScalar R C N l g k≤scalarP U:=by
  intro l k _ hl _ hk
  exact WeightedWidthMajorant.scalar_le R C N l g k U hR hC hN (hl.trans hr) (hg.trans hr) (hk.trans hr)
theorem cycle_mono (X t t' M M' L L':ℕ) (ht:t≤t') (hm:M≤M') (hl:L≤L'):
    cycleP X t M L≤cycleP X t' M' L':=by
  unfold cycleP WeightedAttemptCycle.copyP WeightedAttemptCycle.staticP WeightedRawAttemptRearm.price WeightedRawAttempt.inputP WeightedRawAttempt.priceP
    WeightedGreedyRoute.greedyBound WeightedGreedyRoute.sourceBound GreedyBox.uniformPrice GreedyRows.polynomial GreedyRows.headBound
  gcongr
def queueP (U M:ℕ):ℕ:=1+2*U^4*recBound U U M
def clockP (U M:ℕ):ℕ:=
    U*ThresholdTriples.lClock (U+1) U+2+(U+2)+(2*U^4*cycleP (scalarP U) (2*U*U) M (queueP U M)+2)+
      2*U^4*(7*(U+M+U)+11)+3
theorem clock_bound (U R N r g M M':ℕ) (hR:R≤U) (hN:N≤U) (hr:r≤U) (hg:g≤r) (hM:M≤M'):
    r*ThresholdTriples.lClock (r+1) g+2+(g+2)+(2*r^4*cycleP (scalarP U) (2*r*g) M (1+2*r^4*recBound R N M)+2)+
      2*r^4*(7*(R+M+N)+11)+3≤clockP U M':=by
  have hg':g≤U:=hg.trans hr
  have hL:1+2*r^4*recBound R N M≤queueP U M':=by unfold queueP recBound;gcongr
  have ht:2*r*g≤2*U*U:=by gcongr
  have hc:=cycle_mono (scalarP U) (2*r*g) (2*U*U) M M' (1+2*r^4*recBound R N M) (queueP U M') ht hM hL
  have htr:ThresholdTriples.lClock (r+1) g≤ThresholdTriples.lClock (U+1) U:=by unfold ThresholdTriples.lClock ThresholdTriples.kClock;gcongr
  unfold clockP
  gcongr
def inputP (U M A:ℕ):ℕ:=U^3+U^2+U+M+A+3
theorem input_bound (U R C N r g:ℕ) (I M Y mid out:List Bool)
    (hR:R≤U) (hC:C≤U) (hN:N≤U) (hr:r≤U) (hg:g≤U)
    (hI:I.length≤U^2) (hM:M.length≤U^3) (hY:Y.length≤U^3):
    Bounded (input R C N r g I M Y mid out).stk (inputP U mid.length out.length):=by
  intro j;cases j with
  | triples b=>
    change (ThresholdTriples.owners r 0 0 1 2 1 g 0 [] [false] b).length≤_
    cases b with
    | value f=>cases f <;> simp [ThresholdTriples.owners,ThresholdTriples.tok,ThresholdTriples.val,inputP]
    | lRem=>simp [ThresholdTriples.owners,ThresholdTriples.tok,inputP];omega
    | mult=>simp [ThresholdTriples.owners,ThresholdTriples.tok,inputP];omega
    | _=>simp [ThresholdTriples.owners,ThresholdTriples.tok,inputP]
  | cycle b=>cases b with
    | inl b=>cases b with
      | source i=>fin_cases i <;> simp [input,owners,cfg,cycleInput,WeightedAttemptCycle.owners,WeightedAttemptCopy.raw,FiniteFanout.owners,inputP] <;> omega
      | child k=>by_cases hk:k=.out <;> simp [input,owners,cfg,cycleInput,WeightedAttemptCycle.owners,FiniteFanout.owners,WeightedRawAttemptRearm.parked,inputP,hk]
      | work=>exact Nat.zero_le _
    | inr j=>cases j <;> exact Nat.zero_le _
  | reverseTemp b=>exact Nat.zero_le _
  | out=>change out.length≤_;unfold inputP;omega

open SharpSparseBases.Algorithm WeightedGreedy
open DescriptorDataBound
open WeightedAttemptCycle (allChecked)
variable {R C N d:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
variable {b:Fin d→ℕ} {F:Finset (GridCell (Fin R) (Fin N) Z)} {draw:GridDraw Z b}
theorem encoded_source_compact (U:ℕ) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F draw)
    (hR:0<R) (hC:0<C) (hN:0<N) (r g:ℕ) (hg:0<g) (hgr:g≤r)
    (hRU:R≤U) (hCU:C≤U) (hNU:N≤U) (hrU:r≤U)
    (order:∀i,List (Z i)) (costMid:Fin d→ℚ) (costLast:ℚ) (acc:List (List Bool)):
    let I:=GridRowColumns G
    let marks:=gridMarks E G
    let mid:=GreedyBox.middleMask order (fun i=>Finset.univ.image (draw i))
    let masks:=(allChecked E G hN r g costMid costLast).map (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)
    ∃ n≤clockP U mid.length,∃ s:Bank→List Bool,Ticks (TM2.step machine) n
      (input R C N r g (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks) mid (TrialList.queueWire acc))
      (cfg none none s) ∧ s .out=TrialList.queueWire (masks.reverse++acc):=by
  intro I marks mid masks
  obtain ⟨n,hn,s,hRun,hout⟩:=encoded_source (scalarP U) E G hR hC hN r g hg hgr
      (hRU.trans (scale_ge U)) (hCU.trans (scale_ge U)) (hNU.trans (scale_ge U))
      (scalar_bound hRU hCU hNU hrU hgr) order costMid costLast acc
  have hc:=clock_bound U R N r g mid.length mid.length hRU hNU hrU hgr le_rfl
  exact ⟨n,hn.trans hc,s,hRun,hout⟩
theorem source_input_bound {R C N:ℕ} (U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (r g:ℕ) (hRU:R≤U) (hCU:C≤U) (hNU:N≤U) (hrU:r≤U) (hgU:g≤U) (mid out:List Bool):
    Bounded (input R C N r g (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks) mid out).stk (inputP U mid.length out.length):=by
  apply input_bound _ _ _ _ _ _ _ _ _ _ _ hRU hCU hNU hrU hgU
  · rw [dense_length,pow_two];gcongr
  · rw [marked_length,pow_succ,pow_two];gcongr
  · rw [ymarked_length,pow_succ,pow_two];gcongr
theorem encoded_source_one_tape (U:ℕ) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F draw)
    (hR:0<R) (hC:0<C) (hN:0<N) (r g:ℕ) (hg:0<g) (hgr:g≤r)
    (hRU:R≤U) (hCU:C≤U) (hNU:N≤U) (hrU:r≤U)
    (order:∀i,List (Z i)) (costMid:Fin d→ℚ) (costLast:ℚ) (acc:List (List Bool)):
    let I:=GridRowColumns G
    let marks:=gridMarks E G
    let mid:=GreedyBox.middleMask order (fun i=>Finset.univ.image (draw i))
    let masks:=(allChecked E G hN r g costMid costLast).map (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)
    let A:=TrialList.queueWire acc
    ∃ s:Bank→List Bool,∃ tape:TapeCfg Alphabet Phase Register,
      ∃ n≤SingletonTape.ordinaryClock (inputP U mid.length A.length) (clockP U mid.length) 6,
      TrCfg (cfg none none s) tape ∧ Ticks (TM1.step (tr machine)) n
        (packedTape (inputP U mid.length A.length) (input R C N r g (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks) mid A)) tape ∧
        s .out=TrialList.queueWire (masks.reverse++acc):=by
  intro I marks mid masks A
  obtain ⟨n,hn,s,hRun,hout⟩:=encoded_source_compact U E G hR hC hN r g hg hgr hRU hCU hNU hrU order costMid costLast acc
  have hb:=source_input_bound U I marks r g hRU hCU hNU hrU (hgr.trans hrU) mid A
  obtain ⟨tape,t,ht,htr,hrun⟩:=ordinary_run _ _ _ n _ hb hn hRun
  exact ⟨s,tape,t,ht,htr,hrun,hout⟩
end WeightedThresholdMaster
end
end SharpSparseBases.Algorithm.Binary
