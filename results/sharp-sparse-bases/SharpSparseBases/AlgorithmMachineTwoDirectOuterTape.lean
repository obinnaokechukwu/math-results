module
public import SharpSparseBases.AlgorithmMachineTwoDirectOuterLoop

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
namespace ResidualCheck
deriving instance Fintype for Phase
end ResidualCheck
namespace TwoDirectOuter
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open TwoSampleRowSource TwoDirectFeedback
local instance hEq4:DecidableEq H:=TwoDirectOuter.hEq
local instance hFinite4:Fintype H:=TwoDirectOuter.hFinite
deriving instance Fintype for Phase
instance {D:ℕ}:Inhabited (Phase D):=⟨.done⟩
private theorem stmt_support {D:ℕ} (q:Stmt D):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (keep:H→Bool):∃ S,TM1.Supports (tr (machine keep)) S:=by
  have h:TM2.Supports (machine keep) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
variable {N r:ℕ}
def inputMax (X w V:ℕ):ℕ:=TwoDirectRoundHost.inputMax X w+V+X+1
theorem input_bound (keep:H→Bool) (template:H→List Bool) (X w V:ℕ) (T:TwoTable N r N) (S:Finset (Fin r))
    (x:Fin N) (n:ℕ) (side:Bool) (cur old:TwoBox N N) (valid:Bool)
    (hN:N≤X) (hr:r≤X) (hn:n≤X) (hV:templateFits keep template V):
    Bounded (cfg (some (.head side)) none (TwoDirectRoundHost.input side T S x w cur old valid).stk
          (StaticFrameRefresh.source keep template) (List.replicate n false) (terminalSeedRow x) (terminalSeedCol N)).stk
      (inputMax X w V):=by
  have h:=TwoDirectRoundHost.input_bound side X w T S x cur old valid hN hr
  intro j;cases j with
  | frame j=>cases j with
    | child j=>exact (h j).trans (by unfold inputMax;omega)
    | source i=>
      have hi:keep (StaticFrameRefresh.slots keep i)=false:=(FiniteDrain.scratchSlots_exact keep _).mp ⟨i,rfl⟩
      have h':(StaticFrameRefresh.source keep template i).length≤V:=hV _ hi
      exact h'.trans (by unfold inputMax;omega)
    | work=>simp [cfg,owners,FiniteFanout.owners]
  | fuel=>simp [cfg,owners,inputMax];omega
  | terminalRow=>simp [cfg,owners,terminalSeedRow,Bitmap.mask_length,inputMax];omega
  | terminalCol=>simp [cfg,owners,terminalSeedCol,Bitmap.mask_length,inputMax];omega
  | checkSaved=>simp [cfg,owners]
def ordinaryBound (X w V:ℕ):ℕ:=TwoAllCandidates.tapeClock (loopClock X w V X) (inputMax X w V)
theorem run_one_tape (keep:H→Bool) (template:H→List Bool) (X J w V:ℕ) (T:TwoTable N r N) (x:Fin N)
    (hw:AxisCompactWidth.pivotWidth 0 J X≤w) (hwpos:0<w) (hP:X<2^w)
    (hNX:N≤X) (hrX:r≤X) (hN:0<N) (hD:0<StaticFrameRefresh.D keep)
    (hV:templateFits keep template V) (hCorrect:rearmCorrect keep template T x w)
    (n:ℕ) (S:Finset (Fin r)) (hcard:S.card≤n) (hn:n≤X) (side:Bool) (cur old:TwoBox N N) (valid:Bool):
    ∃ out:Cfg (StaticFrameRefresh.D keep),∃ z:TapeCfg Alphabet (Phase (StaticFrameRefresh.D keep)) Register,
      ∃ m≤ordinaryBound X w V,TrCfg out z ∧ out.l=none ∧ out.var=none ∧
      out.stk bestKey=Recount.sourceRow (order N) (answer valid T x n S cur old) ∧
      Ticks (TM1.step (tr (machine keep))) m (packedTape (inputMax X w V)
        (cfg (some (.head side)) none (TwoDirectRoundHost.input side T S x w cur old valid).stk
          (StaticFrameRefresh.source keep template) (List.replicate n false) (terminalSeedRow x) (terminalSeedCol N))) z:=by
  obtain ⟨t,ht,out,h,hl,hv,hbest⟩:=run keep template X J w V T x hw hwpos hP hNX hrX hN hD hV hCorrect n S hcard side cur old valid
  have ht':t≤loopClock X w V X:=ht.trans (by unfold loopClock;gcongr)
  have hb:=input_bound keep template X w V T S x n side cur old valid hNX hrX hn hV
  obtain ⟨z,m,hm,hz,hh⟩:=translate_run (machine keep) h (packedTape_related _ _ hb) _ 5 hb (calls keep)
  refine ⟨out,z,m,hm.trans ?_,hz,hl,hv,hbest,hh⟩
  unfold ordinaryBound TwoAllCandidates.tapeClock
  exact Nat.mul_le_mul ht' (by omega)
theorem direct_program_one_tape (keep:H→Bool) (template:H→List Bool) (X J w V:ℕ) (T:TwoTable N r N) (x:Fin N)
    (hw:AxisCompactWidth.pivotWidth 0 J X≤w) (hwpos:0<w) (hP:X<2^w)
    (hNX:N≤X) (hrX:r≤X) (hN:0<N) (hD:0<StaticFrameRefresh.D keep)
    (hV:templateFits keep template V) (hCorrect:rearmCorrect keep template T x w) (S:Finset (Fin r)):
    ∃ out:Cfg (StaticFrameRefresh.D keep),∃ z:TapeCfg Alphabet (Phase (StaticFrameRefresh.D keep)) Register,
      ∃ m≤ordinaryBound X w V,TrCfg out z ∧ out.l=none ∧ out.var=none ∧
      out.stk bestKey=Recount.sourceRow (order N) (directTwoProgram T x S) ∧
      Ticks (TM1.step (tr (machine keep))) m (packedTape (inputMax X w V)
        (cfg (some (.head false)) none (TwoDirectRoundHost.input false T S x w emptyGridBox emptyGridBox false).stk
          (StaticFrameRefresh.source keep template) (List.replicate S.card false) (terminalSeedRow x) (terminalSeedCol N))) z:=by
  have hs:S.card≤r:=by simpa using Finset.card_le_univ S
  exact run_one_tape keep template X J w V T x hw hwpos hP hNX hrX hN hD hV hCorrect S.card S le_rfl (hs.trans hrX) false emptyGridBox emptyGridBox false
end TwoDirectOuter
end
end SharpSparseBases.Algorithm.Binary
