module
public import SharpSparseBases.AlgorithmMachineTwoDirectRawInit

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRawProgram
open Turing Turing.TM2to1 CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open TwoDirectRawLayout
open TwoDirectRoundRefresh (keep template)
open TwoDirectRawDataAlias (hostWords)
open TwoSampleRowSource TwoDirectFeedback
noncomputable section
set_option synthInstance.maxSize 100000
set_option maxRecDepth 1000000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 5000000
deriving instance Fintype for Phase
instance :Inhabited Phase:=⟨.done⟩
theorem calls (p:Phase):stackCalls (machine p)≤9:=by
  cases p with
  | raw q=>rw [machine,relocate_calls];exact (TwoOriginalPivotWidth.calls q).trans (by decide)
  | seed q=>rw [machine,relocate_calls];exact TwoDirectScratchSeed.stack_calls q
  | outer q=>rw [machine,relocate_calls];exact (TwoDirectPreparedOuter.calls q).trans (by decide)
  | _=>simp [machine,stackCalls]
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
theorem input_bound (tab:List Bool) (N C x X:ℕ) (hN:N≤X) (hC:C≤X) (hx:x≤X) (hL:tab.length≤DirectRequestLoop.tableSize X):
    Bounded (input tab N C x).stk (TwoDirectRawClockBounds.inputP X):=by
  have h:=TwoOriginalPivotWidth.input_bound tab N C x X hN hC hx hL
  intro j;cases j with
  | raw k=>exact h k
  | _=>simp [input,rawOwners]
variable {N C:ℕ}
theorem encoded_source_one_tape_conditional (T:TwoTable N C N) (x:Fin N)
    (hfill:fillCorrect T x)
    (hCorrect:TwoDirectOuter.rearmCorrect keep (template T x (TwoPivotWidthSource.width N C)) T x (TwoPivotWidthSource.width N C))
    (hEq:StaticFrameRefresh.source keep (hostWords T x)=StaticFrameRefresh.source keep (template T x (TwoPivotWidthSource.width N C))):
    let X:=N+C
    let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
    ∃ out:Cfg,∃ z:TapeCfg Alphabet Phase Register,∃ t≤TwoDirectRawClockBounds.ordinaryClock X,
      TrCfg out z ∧ out.l=none ∧ out.var=none ∧
      out.stk bestKey=Recount.sourceRow (order N) (directTwoProgram T x Finset.univ) ∧
      Ticks (TM1.step (tr machine)) t (packedTape (TwoDirectRawClockBounds.inputP X) (input tab N C x.val)) z:=by
  intro X tab
  obtain ⟨n,hn,out,h,hl,hvar,hbest⟩:=actual_conditional T x hfill hCorrect hEq
  have hN:N≤X:=by dsimp [X];omega
  have hC:C≤X:=by dsimp [X];omega
  have hL:=DirectRequestLoop.table_bound T X hN hC hN
  have hb:=input_bound tab N C x.val X hN hC (x.isLt.le.trans hN) hL
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run machine h (packedTape_related _ _ hb) _ 9 hb calls
  refine ⟨out,z,t,ht.trans ?_,hcfg,hl,hvar,hbest,htrace⟩
  change n≤TwoDirectRawClockBounds.clockP X at hn
  unfold TwoDirectRawClockBounds.ordinaryClock
  exact Nat.mul_le_mul hn (by omega)
end
end SharpSparseBases.Algorithm.Binary.TwoDirectRawProgram
