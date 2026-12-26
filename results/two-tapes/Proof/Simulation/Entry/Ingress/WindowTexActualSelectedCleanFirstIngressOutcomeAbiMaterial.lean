module
public import WindowTexActualFirstIngressMeasuredOutcomeMaterial
public import WindowTexActualSelectedFirstIngressBranchRawReaderChartsMaterial
public import WindowTexActualLaneGuideThreeReturnMaterial
public import WindowTexActualSharedUnitRawSetterMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual measured positive/zero local outcome has precisely the
raw metadata needed by the selected same-P global child inlet. The
saved code is the literal original return digit, RecordEnd is the
distinct tagged bit, and the zero high bit follows from the actual
single-column staged choice read and the branch's actual protected-A
tuple, not from a classified state or a later recursive execution. -/
theorem texActualSelectedCleanFirstIngressOutcomeAbiMaterial {p a b k g : Nat}
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (_hB : 0<TexFixedArithRaw b) (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg : 0<g)
    (C : TexActualR6FirstDirectFixedBanksMaterial k (2*TexSelectedAllocatorFullA p a)
      (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (seed : Configuration (texActualR6FirstDirectStageModeCountMaterial k) (2*TexSelectedAllocatorFullA p a)
      (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (stagePaid localPaid e m : Nat) (A1 Bc : Int) (ownsA ownsB : Int→Prop) :
    let gr:=texEpochRecordGuidePos hg
    let high:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize g)
      (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let y:=run C.stage seed stagePaid
    let total:=stagePaid+1+localPaid
    let R:=run (texActualR6FirstDirectFixedIngressTableMaterial C)
      (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 seed)))
    let out:=R total
    TexActualFirstIngressMeasuredOutcomeMaterial hp hA hd hr hg C seed stagePaid localPaid e m Bc ownsA ownsB →
    y.headA=A1 →
    (∀ i<2^e,high (y.tapeA (y.headA+Int.ofNat i))=decide (i+1=2^e)) →
    (∀ t<total,(R t).state≠texActualR6FirstDirectPositiveTerminalMaterial k ∧
      (R t).state≠texActualR6FirstDirectZeroTerminalMaterial k) ∧
    out.state=(if e=0 then texActualR6FirstDirectZeroTerminalMaterial k else texActualR6FirstDirectPositiveTerminalMaterial k) ∧
    out.headA=A1 ∧ out.headB=Bc ∧ code (out.tapeB (Bc-1))=1 ∧
    (∀ i<e,let w:=out.tapeB (Bc+Int.ofNat i)
      let headWord:=unitRulerOld hr (stationarySlotOld gr w)
      texActualSharedUnitTokenMaterial hr gr w=true ∧
      rulerLowBit (texHeaderFlags hd headWord)=decide (i=0) ∧
      rulerHighBit (texHeaderFlags hd headWord)=decide (i+1=e)) ∧
    (e=0 → texActualSharedUnitTokenMaterial hr gr (out.tapeB Bc)=false ∧ high (out.tapeA A1)=true) ∧
    (∀ i≤4*m,stationaryTaggedSlotLast
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr (out.tapeB (Bc+Int.ofNat e+Int.ofNat i))))))=
        (if i=4*m then (1:Fin 2) else 0)) ∧
    (∀ z,z<Bc-1 → out.tapeB z=y.tapeB z) ∧
    ∀ t≤total,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro gr high code y total R out outcome stageHead choiceChart
  obtain ⟨early,terminal,atA,atB,branchHeader,caller,_data,recordEnd,heldA,exterior,visits⟩:=outcome
  have highFactor (w : Fin (2*TexSelectedAllocatorFullA p a)) : high w=
      rulerHighBit (unitRulerBits (unitRulerOld ha (texActualDonorProtectedMaterial hp hA w).2.2.2.2)) :=rfl
  have callerCode : code (out.tapeB (Bc-1))=1 :=caller
  refine ⟨early,terminal,atA.trans stageHead,atB,callerCode,?_,?_,recordEnd,exterior,visits⟩
  · intro i hi
    have nz : e≠0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hi)
    let H:=texChildHeaderPackedWriter hd
    have fields : ∀ i<e,let w:=unitRulerOld hr (stationarySlotOld gr (out.tapeB (Bc+Int.ofNat i)))
        H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e) := by
      simpa only [ite_eq_right nz] using branchHeader
    exact fields i hi
  · intro zero
    let H:=texChildHeaderPackedWriter hd
    have fields : let w:=unitRulerOld hr (stationarySlotOld gr (out.tapeB Bc))
        H.token w=false ∧ H.first w=false ∧ H.last w=false := by
      simpa only [ite_eq_left zero] using branchHeader
    have prior : high (y.tapeA A1)=true := by
      have h:=choiceChart 0 (Nat.two_pow_pos e)
      have h' : high (y.tapeA (y.headA+(0:Int)))=decide (0+1=2^e) := h
      have observed : high (y.tapeA A1)=decide ((0:Nat)+1=2^0) := by
        simpa only [stageHead,Int.add_zero,zero] using h'
      exact observed.trans (by decide)
    have sameHigh : high (out.tapeA A1)=high (y.tapeA A1) := by
      rw [highFactor,highFactor,heldA A1]
    exact ⟨fields.1,sameHigh.trans prior⟩

end TwoTapes.Physical.Preparation
