module
public import SharpSparseBases.AlgorithmMachineWeightedJobSource
public import SharpSparseBases.AlgorithmMachineWeightedJobClock

/-! Exact ordinary tape source job packet with no compact-factor
field in the supplied input. Other fields and unary addressing
requests remain explicit. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedJobPack
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open WeightedTagSource
theorem source_packet_one_tape (b T W M V i : ℕ) {B N : ℕ} (d : Descr B N) (pre : List (ColumnToken B N))
    (rest : List (List (ColumnToken B N))) (tail : List Bool) (hb : 0<b) :
    let w:=sourceWidth T W pre rest
    let req:=WeightedMask.factorsRequests d.kind ((pre.map fun t=>[t])++rest)
    let ts:=supports d pre rest
    let rawMask:=WeightedMask.mask d.kind
    let fields:=sourceFields b T W V i d pre rest
    let job:=RawScoreLoop.sourceJob b T W M V pre rest (term d) i
    let L:=inputLen b w rawMask req fields tail
    ∃ z : TapeCfg Alphabet Phase Reg,∃ n≤tapeClock b w L,
      TrCfg (output job.sign b w rawMask ts fields tail) z ∧
      (output job.sign b w rawMask ts fields tail).stk (.writer none)=job.wire++tail ∧
      Ticks (TM1.step (tr (machine job.sign))) n (packedTape L (input b w rawMask req fields tail)) z := by
  dsimp
  have hW : 0<sourceWidth T W pre rest:=by unfold sourceWidth;omega
  obtain ⟨z,n,hn,hr,ht⟩:=encoded_one_tape (decide (0≤(term d).multiplier.num)) b (sourceWidth T W pre rest)
    (WeightedMask.mask d.kind) (WeightedMask.factorsRequests d.kind ((pre.map fun t=>[t])++rest))
    (supports d pre rest) (sourceFields b T W V i d pre rest) tail hb hW
    (WeightedMask.factors_valid _ _) (WeightedMask.source_request_exact d pre rest)
  obtain ⟨_,_,_,he⟩:=source_packet b T W M V i d pre rest tail hb
  exact ⟨z,n,hn,hr,he,ht⟩
end SharpSparseBases.Algorithm.Binary.WeightedJobPack
