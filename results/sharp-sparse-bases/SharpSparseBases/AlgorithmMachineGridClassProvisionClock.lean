module
public import SharpSparseBases.AlgorithmMachineGridClassProvisionSource
public import SharpSparseBases.AlgorithmMachineGridProvisionEndpoint
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridClassProvisionLink
noncomputable section
instance {d:ℕ}:Inhabited (Phase d):=⟨.done⟩
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker LocalOdometer
open CountedTapeShuttle (TapeCfg)
def trialP (H W:ℕ):ℕ:=3*W+4+(3*(H*W*(2*W+1))+4)+(3*W+4)+(3*W+4)+(3*W+4)+(3*W+4)+
  (7*W+3)+3*W+3+CandidateBuild.totalClock W (H*W) W+1
def classOneP (H W:ℕ):ℕ:=1+4*(H*W)+4+trialP H W+11*W+5*(2*(H*W)+2*W+2)+20+LevelMatch.clock W W+1
def classP (H W:ℕ):ℕ:=W^H*SingleMaskEnum.oneClock H W+1+W^H*classOneP H W+3
def classInputP (H W:ℕ):ℕ:=W+1+W+H*W+W+W+H*W*(2*W+1)+3*W
theorem trial_bound (H W w L:ℕ) (requests:List Recount.Request) (residual:List Bool)
    (hw:w≤W) (hL:L≤H*W) (hreq:requests.length≤W) (hi:(Recount.recountWire requests).length≤W) (hr:residual.length≤W):
    TrialEvaluate.clock w 1 L (CellClassify.zeroWeights L) requests residual≤trialP H W:=by
  have hz:(WeightScan.rawWeights w (CellClassify.zeroWeights L)).length≤H*W*(2*W+1):=by
    rw [WeightScan.rawWeights_length];simp [CellClassify.zeroWeights]
    exact Nat.mul_le_mul hL (by omega)
  have hc:=Recount.clock_le requests
  have hbuild:CandidateBuild.totalClock w L requests.length≤CandidateBuild.totalClock W (H*W) W:=by
    unfold CandidateBuild.totalClock CandidateBuild.clock CandidateBuild.zeroClock WeightScan.clock MaskCount.clock RecordEmit.clock
    gcongr
  unfold TrialEvaluate.clock TrialEvaluate.copyClock TrialEvaluate.staticWords trialP
  simp only [bits_length,List.length_reverse]
  omega
theorem class_clock_bound (H W w L target cap:ℕ) (requests:List Recount.Request) (residual:List Bool)
    (hw:w≤W) (hL:L≤H*W) (ht:target≤W) (hc:cap≤W^H)
    (hreq:requests.length≤W) (hi:(Recount.recountWire requests).length≤W) (hr:residual.length≤W):
    ClassDense.clock H W L cap w target requests residual≤classP H W:=by
  have htr:=trial_bound H W w L requests residual hw hL hreq hi hr
  have hOne:ClassList.oneClock w L target requests residual≤classOneP H W:=by
    unfold ClassList.oneClock CellClassify.clock classOneP LevelMatch.clock
    omega
  have h1:=Nat.mul_le_mul_right (SingleMaskEnum.oneClock H W) hc
  have h2:=Nat.mul_le_mul hc hOne
  unfold ClassDense.clock classP
  omega
theorem class_input_bound (H W w L target:ℕ) (requests:List Recount.Request) (residual:List Bool)
    (hw:w≤W) (hL:L≤H*W) (ht:target≤W) (hi:(Recount.recountWire requests).length≤W) (hr:residual.length≤W):
    ClassDense.inputSize W w L target requests residual≤classInputP H W:=by
  have hz:(WeightScan.rawWeights w (CellClassify.zeroWeights L)).length≤H*W*(2*W+1):=by
    rw [WeightScan.rawWeights_length];simp [CellClassify.zeroWeights]
    exact Nat.mul_le_mul hL (by omega)
  unfold ClassDense.inputSize TrialEvaluate.size classInputP
  omega
theorem ordinary_run {d:ℕ} (a b:Cfg d) (n L T:ℕ) (h:Ticks (TM2.step (machine d)) n a b) (hn:n≤T) (hL:Bounded a.stk L):
    ∃ z:TapeCfg Alphabet (Phase d) Reg,∃ t≤GridFinalProjection.tapeClock L T,TrCfg b z ∧
      Ticks (TM1.step (tr (machine d))) t (packedTape L a) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run (machine d) h (packedTape_related _ _ hL) _ 5 hL (stack_calls d)
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold GridFinalProjection.tapeClock
  exact Nat.mul_le_mul hn (by omega)
theorem input_bound {d:ℕ} (a:ClassDense.Bank (d+2)→List Bool) (b:GridProvisionJoin.Bank d→List Bool) (A B:ℕ)
    (ha:Bounded a A) (hb:Bounded b B):Bounded (owners a b) (A+B):=by
  intro k;cases k with
  | classData j=>exact (ha j).trans (by omega)
  | provision j=>cases j with
    | prep j=>cases j <;> first | exact Nat.zero_le _ | (exact (hb (.prep _)).trans (by omega))
    | grid j=>exact (hb (.grid j)).trans (by omega)
end
end SharpSparseBases.Algorithm.Binary.GridClassProvisionLink
