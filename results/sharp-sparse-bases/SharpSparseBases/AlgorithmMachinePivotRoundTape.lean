module
public import SharpSparseBases.AlgorithmMachinePivotLoopBudget
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section

/- The generic arithmetic phase dictionaries are local: other independent
controllers use the same phase types and may already export their own
enumeration. No duplicate global deriving-generated helper names. -/
namespace PivotDictionary
private def addCode : AddPair.Phase→Packet.Phase ⊕ AdditionTM2.Phase ⊕ Unit
  | .pack p=>.inl p | .add p=>.inr (.inl p) | .done=>.inr (.inr ())
private theorem addInj:Function.Injective addCode:=by intro a b h;cases a <;> cases b <;> simp_all [addCode]
local instance : Finite AddPair.Phase:=Finite.of_injective addCode addInj
local instance : Fintype AddPair.Phase:=Fintype.ofFinite _
private def ratioCode : RatioCompare.Phase→(Bool×MultiplicationTM2.Phase) ⊕ Packet.Phase ⊕ Compare.Phase ⊕ Unit
  | .mul b p=>.inl (b,p) | .pack p=>.inr (.inl p) | .cmp p=>.inr (.inr (.inl p)) | .done=>.inr (.inr (.inr ()))
private theorem ratioInj:Function.Injective ratioCode:=by intro a b h;cases a <;> cases b <;> simp_all [ratioCode]
local instance : Finite RatioCompare.Phase:=Finite.of_injective ratioCode ratioInj
local instance : Fintype RatioCompare.Phase:=Fintype.ofFinite _
private def preserveCode : RatioPreserve.Phase→(RatioPreserve.Operand×CopyWord.Phase) ⊕ RatioCompare.Phase ⊕ Unit
  | .copy o p=>.inl (o,p) | .ratio p=>.inr (.inl p) | .done=>.inr (.inr ())
private theorem preserveInj:Function.Injective preserveCode:=by intro a b h;cases a <;> cases b <;> simp_all [preserveCode]
local instance : Finite RatioPreserve.Phase:=Finite.of_injective preserveCode preserveInj
local instance : Fintype RatioPreserve.Phase:=Fintype.ofFinite _
private def gridCode : GridWordMulAdd.Phase→ReverseMove.Phase ⊕ MulAdd.Phase ⊕ Unit
  | .rev p=>.inl p | .calcWord p=>.inr (.inl p) | .done=>.inr (.inr ())
private theorem gridInj:Function.Injective gridCode:=by intro a b h;cases a <;> cases b <;> simp_all [gridCode]
local instance : Finite GridWordMulAdd.Phase:=Finite.of_injective gridCode gridInj
local instance : Fintype GridWordMulAdd.Phase:=Fintype.ofFinite _

deriving instance Fintype for PivotCoverageStep.Phase
deriving instance Fintype for PivotTargetFlags.Phase
deriving instance Fintype for PivotMissEval.Phase
deriving instance Fintype for PivotTargetMiss.Phase
deriving instance Fintype for PivotCoverageChoose.Phase
deriving instance Fintype for PivotTargetContribution.Phase
deriving instance Fintype for PivotCoverageLoop.Phase
deriving instance Fintype for PivotQueueZeroFlags.Phase
deriving instance Fintype for PivotQueueCount.Phase
deriving instance Fintype for PivotPowerEval.Phase
deriving instance Fintype for PivotCostOperands.Phase
deriving instance Fintype for PivotCoverageFromQueue.Phase
deriving instance Fintype for PivotHeadUnion.Phase
deriving instance Fintype for PivotBranch.Phase
deriving instance Fintype for PivotDecisionLayout.Phase
deriving instance Fintype for PivotChoiceApply.Phase
deriving instance Fintype for PivotRoundLoop.Phase
end PivotDictionary

namespace PivotRoundLoop
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
instance :Inhabited Phase:=⟨.done⟩
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+4*(2*(L+4*T)+3))
theorem ordinary_run (a b:Cfg) (n L T:ℕ) (h:Ticks (TM2.step machine) n a b) (hn:n≤T) (hB:Bounded a.stk L):
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤tapeClock L T,TrCfg b z ∧ Ticks (TM1.step (tr machine)) t (packedTape L a) z:=by
  obtain ⟨z,t,ht,hrel,htrace⟩:=translate_run machine h (packedTape_related _ _ hB) _ 4 hB stack_calls
  refine ⟨z,t,ht.trans ?_,hrel,htrace⟩
  unfold tapeClock
  rw [Nat.mul_comm n 4]
  gcongr
def inputP (d S P:ℕ):ℕ:=P*(2*P+2)+1+AxisCompactWidth.pivotWidth d S P+P
def clockP (d S P:ℕ):ℕ:=P*roundBound P P (AxisCompactWidth.pivotWidth d S P) P+2
theorem roundBound_mono {C P N w H:ℕ} (hC:C≤P):roundBound C N w H≤roundBound P N w H:=by
  dsimp [roundBound,preBound,countBound,covBound,PivotCoverageLoop.stagePrice]
  gcongr
theorem source_input_bound {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (d S P s B W:ℕ)
    (hC:C≤P) (hm:ms.length≤P):
    Bounded (ready ms U (AxisCompactWidth.pivotWidth d S P) s B W []) (inputP d S P):=by
  refine bound_mono (ready_bound ms U (AxisCompactWidth.pivotWidth d S P) s B W []) ?_
  unfold inputP initBound
  rw [queue_length]
  simp only [List.length_nil,Nat.add_zero]
  gcongr

theorem encoded_source_one_tape {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (d S P s B W D:ℕ)
    (hs:0<s) (hD:0<D) (hsP:s≤P) (hC:C≤P) (hm:ms.length≤P)
    (hW:W≤2^AxisSelectedWeight.sourceWidth d S)
    (hB:B+ms.length*W≤(2*P+d+1)*2^AxisSelectedWeight.sourceWidth d S):
    let w:=AxisCompactWidth.pivotWidth d S P
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤tapeClock (inputP d S P) (clockP d S P),∃ (V:Finset (Fin C)) (B':ℕ),
      TrCfg (cfg none none (ready [] V w s B' W ((SharpSparseBases.Algorithm.pivotSelect (1/(s:ℚ)) ((B:ℚ)/D) U
          (PivotInteger.columns D W ms)).reverse))) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputP d S P) (cfg (some .next) none (ready ms U w s B W []))) z:=by
  intro w
  obtain ⟨n,hn,V,B',h⟩:=encoded_source ms U d S P s B W D hs hD hsP hC hm hW hB
  have hn':n≤clockP d S P:=by
    unfold clockP
    exact hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (roundBound_mono hC)) _)
  obtain ⟨z,t,ht,hrel,htrace⟩:=ordinary_run _ _ n _ _ h hn' (source_input_bound ms U d S P s B W hC hm)
  exact ⟨z,t,ht,V,B',hrel,htrace⟩
end PivotRoundLoop
end
end SharpSparseBases.Algorithm.Binary
