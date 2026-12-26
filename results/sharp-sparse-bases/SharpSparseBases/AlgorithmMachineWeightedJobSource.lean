module
public import SharpSparseBases.AlgorithmMachineWeightedJobPack
public import SharpSparseBases.AlgorithmMachineRawScoreLoopSource

/-! Literal source term job ready fields, with the compact factor
field omitted entirely. The actual incidence-mask and address-driven
factor writer computes that field, then emits exactly the consumer
RawScoreLoop.sourceJob serial packet. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedJobPack
open Turing ConditionalTM2
open WeightedTagSource

def sourceWidth {B N : ℕ} (T W : ℕ) (pre : List (ColumnToken B N))
    (rest : List (List (ColumnToken B N))) : ℕ := (pre.length+rest.length)*(T+W)+1
def sourceFields {B N : ℕ} (b T W V i : ℕ) (d : Descr B N) (pre : List (ColumnToken B N))
    (rest : List (List (ColumnToken B N))) : Fin 12→List Bool :=
  let w:=sourceWidth T W pre rest
  let t:=term d
  ![OdometerInit.capsWire t.caps,[false],bits b 0,[false],[],[false,false],
    AddressPair.degreeSingle b t.query,[false],List.replicate w false,
    List.replicate (V-w) false,(bits (w+(V-w)) t.multiplier.num.natAbs).reverse,List.replicate i false]

theorem source_width_exact {B N : ℕ} (b T W M V i : ℕ) (d : Descr B N) (pre : List (ColumnToken B N))
    (rest : List (List (ColumnToken B N))) :
    (RawScoreLoop.sourceJob b T W M V pre rest (term d) i).width=sourceWidth T W pre rest := by
  simp [RawScoreLoop.sourceJob,RawScoreLoop.Job.width,FactorLoop.commonWidth,sourceWidth,aggregate,sampleOf]

theorem actualFields_source {B N : ℕ} (b T W M V i : ℕ) (d : Descr B N) (pre : List (ColumnToken B N))
    (rest : List (List (ColumnToken B N))) :
    actualFields b (sourceWidth T W pre rest) (supports d pre rest) (sourceFields b T W V i d pre rest)=
      (RawScoreLoop.sourceJob b T W M V pre rest (term d) i).fields := by
  have hw:=source_width_exact b T W M V i d pre rest
  have hf : payload b (sourceWidth T W pre rest) (supports d pre rest)=
      CompactFactor.factorsWire b (sourceWidth T W pre rest) (aggregate (sampleOf (term d).factors pre rest)).reverse:=by
    exact WeightedMaskFactors.source_payload b (sourceWidth T W pre rest) d pre rest
  funext j
  fin_cases j <;>
    simp [actualFields,sourceFields,RawScoreLoop.Job.fields,RawScoreLoop.sourceJob,RawScoreLoop.Job.accWidth,
      RawScoreLoop.Job.width,FactorLoop.commonWidth,sourceWidth,aggregate,sampleOf,Function.update]
  simpa [sourceWidth,aggregate,sampleOf] using hf

theorem source_packet (b T W M V i : ℕ) {B N : ℕ} (d : Descr B N) (pre : List (ColumnToken B N))
    (rest : List (List (ColumnToken B N))) (tail : List Bool) (hb : 0<b) :
    let w:=sourceWidth T W pre rest
    let req:=WeightedMask.factorsRequests d.kind ((pre.map fun t=>[t])++rest)
    let ts:=supports d pre rest
    let rawMask:=WeightedMask.mask d.kind
    let fields:=sourceFields b T W V i d pre rest
    let job:=RawScoreLoop.sourceJob b T W M V pre rest (term d) i
    ∃ n≤Recount.clock req+WeightedFactors.loopPrice b w ts+2+
      FieldPacketWriter.size job.fields 12+3,
      Ticks (TM2.step (machine job.sign)) n (input b w rawMask req fields tail)
        (output job.sign b w rawMask ts fields tail) ∧
      (output job.sign b w rawMask ts fields tail).stk (.writer none)=job.wire++tail := by
  dsimp
  have hW : 0<sourceWidth T W pre rest:=by unfold sourceWidth;omega
  obtain ⟨n,hn,h⟩:=encoded_job (decide (0≤(term d).multiplier.num)) b (sourceWidth T W pre rest)
    (WeightedMask.mask d.kind) (WeightedMask.factorsRequests d.kind ((pre.map fun t=>[t])++rest))
    (supports d pre rest) (sourceFields b T W V i d pre rest) tail hb hW
    (WeightedMask.factors_valid _ _) (WeightedMask.source_request_exact d pre rest)
  have hf:=actualFields_source b T W M V i d pre rest
  rw [hf] at hn
  refine ⟨n,hn,h,?_⟩
  simp [output,owners,FieldPacketWriter.output,FieldPacket.owners,RawScoreLoop.Job.wire,hf,RawScoreLoop.sourceJob]

end SharpSparseBases.Algorithm.Binary.WeightedJobPack
