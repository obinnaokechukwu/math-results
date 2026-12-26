module
public import WindowTexActualSelectedFirstReflectRewindMaterial
public import WindowTexActualSelectedSlotOneInclusiveCapMaterial
public import WindowTexActualFirstReflectShortBChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original left-associated Reflect36 front32: the real
mirror/rewind4 followed by inclusive cap28, using exact
current selected B short ruler and A1 origin readers. -/
def texActualSelectedFirstReflectCapTableMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hg : 0<r) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g) :
    Table 32 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  let front:=@texActualSelectedFirstReflectRewindTableMaterial a p (TexFixedArithRaw b) k g r hp ha hA hd hh hr E lane hg filler
  let highB:=fun w=>rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
  let lowB:=fun w=>rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
  let cap:=texActualSelectedSlotOneInclusiveCapTableMaterial h0 hN hw ha hA hp highB lowB
  phaseSpliceTable front cap (3:Fin 4) (0:Fin 28)

/-- Actual front32 through exact measured first mirror/rewind,
then native inclusive cap from its attained output. The
original raw B short ruler factors through the copied raw
control, so its necessary chart is proved, not re-supplied
at the cap. The genuine inclusive cap and retained raw A
hold at the same return A1 and same B high. -/
theorem texActualSelectedFirstReflectCapMeasuredMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hg : 0<r) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (B0 : Int) (m used : Nat) (mp : 0<m) (fit : used≤m) (entry : c.state=0)
    (atHigh : c.headB=B0+Int.ofNat (m-1))
    (template : ∀ i<m,let F:=texActualFirstChildTemplateLensMaterial hp ha hA E lane
      let w:=c.tapeA (c.headA+Int.ofNat i)
      F.pref w=decide (i<used) ∧ F.cap w=decide (i+1=m))
    (shortLow : ∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA (c.tapeA (c.headA+Int.ofNat i)))=decide (i=0))
    (origin : ∀ i≤6*m,texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (mirrorChart : ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (c.tapeB (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m))
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i≤6*m,ownsA (c.headA+Int.ofNat i))
    (grantA : ∀ i≤6*m,writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i) ∧ writesB (B0+Int.ofNat i)) :
    let T:=texActualSelectedFirstReflectCapTableMaterial h0 hN hw ha hA hg hb hp hB hd hh hr E lane filler
    let seed:=phaseSpliceOldCfg 28 (phaseSpliceOldCfg 2 c)
    let paid:=m+m+(18*m+2)
    let y:=run T seed paid
    let field:=fun w j=>@texSharedWindowLaneWord p (TexFixedArithRaw b) k g hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
    TexEpochMeasuredBankCut T seed paid 31 ownsA ownsB ∧
    y.headA=c.headA ∧ y.headB=c.headB ∧
    (∀ i<m,let w:=y.tapeB (B0+Int.ofNat (m-1-i))
      field w lane=(filler,decide (i<used)) ∧
      rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i=0) ∧
      rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i+1=m)) ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=decide (i=6*m)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,(∀ i≤6*m,z≠c.headA+Int.ofNat i)→y.tapeA z=c.tapeA z) ∧
    (∀ z,@texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      @texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ j≠lane,∀ z,field (y.tapeB z) j=field (c.tapeB z) j) ∧
    (∀ z,(∀ i<m,z≠B0+Int.ofNat i)→y.tapeB z=c.tapeB z) := by
  intro T seed paid y field
  let front:=@texActualSelectedFirstReflectRewindTableMaterial a p (TexFixedArithRaw b) k g r hp ha hA hd hh hr E lane hg filler
  let highB:=fun w=>rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
  let lowB:=fun w=>rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
  let cap:=texActualSelectedSlotOneInclusiveCapTableMaterial h0 hN hw ha hA hp highB lowB
  let frontSeed:=phaseSpliceOldCfg 2 c
  let frontPaid:=m+m
  let mid:=run front frontSeed frontPaid
  let next:=phaseSpliceView (0:Fin 2) mid
  obtain ⟨first,atA,atB,heldA,ink,raw,guide,other,outside⟩:=
    @texActualSelectedFirstReflectRewindMeasuredMaterial a p (TexFixedArithRaw b) k g r hp ha hA hd hh hr E lane hg filler c B0 m used mp fit entry atHigh
      template shortLow ownsA ownsB writesB (fun i hi=>leaseA i (by omega)) leaseB
  have nextA : next.headA=c.headA := atA
  have nextB : next.headB=c.headB := atB
  have nextTape : next.tapeA=c.tapeA := heldA
  have addr (i : Nat) (hi : i<m) : signedRulerAddress next.headB .left i=B0+Int.ofNat (m-1-i) := by
    have lim : i≤m-1 := by omega
    rw [nextB,atHigh]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul,Int.ofNat_eq_natCast,Int.natCast_sub lim]
    omega
  have mirrorHeld (i : Nat) (hi : i<m) :
      let w:=mid.tapeB (B0+Int.ofNat (m-1-i))
      highB w=decide (i=0) ∧ lowB w=decide (i+1=m) := by
    let z:=B0+Int.ofNat (m-1-i)
    have fieldEq:=texActualFirstReflectShortBFactorsMaterial hg hb hp hB hd hh hr (mid.tapeB z) (c.tapeB z) (raw z)
    change rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (mid.tapeB z))=decide (i=0) ∧
      rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (mid.tapeB z))=decide (i+1=m)
    rw [fieldEq]
    exact mirrorChart i hi
  have chart (i : Nat) (hi : i<m) : let w:=next.tapeB (signedRulerAddress next.headB .left i)
      highB w=decide (i=0) ∧ lowB w=decide (i+1=m) := by
    dsimp only
    rw [addr i hi]
    exact mirrorHeld i hi
  have currentOrigin (i : Nat) (hi : i≤6*m) : texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (next.tapeA (next.headA+Int.ofNat i))=decide (i=0) := by
    rw [nextTape,nextA]
    exact origin i hi
  have currentLease (i : Nat) (hi : i≤6*m) : ownsA (next.headA+Int.ofNat i) := by
    rw [nextA]
    exact leaseA i hi
  have currentGrant (i : Nat) (hi : i≤6*m) : writesA (next.headA+Int.ofNat i) := by
    rw [nextA]
    exact grantA i hi
  have currentB (i : Nat) (hi : i<m) : ownsB (signedRulerAddress next.headB .left i) := by
    rw [addr i hi]
    exact (leaseB _ (by omega)).1
  let capSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (texFixedForwardPairSeed 5 next))
  let capPaid:=18*m+2
  let final:=run cap capSeed capPaid
  obtain ⟨capCut,cA,cB,cTape,caps,cRaw,cOutside⟩:=
    texActualSelectedSlotOneInclusiveCapMeasuredMaterial h0 hN hw ha hA hp highB lowB next m mp rfl chart currentOrigin
      ownsA ownsB writesA currentLease currentGrant currentB
  have seedEq : capSeed=phaseSpliceView (0:Fin 28) mid := rfl
  have second : TexEpochMeasuredBankCut cap (phaseSpliceView (0:Fin 28) mid) capPaid 27 ownsA ownsB := by
    rw [←seedEq]
    exact capCut
  obtain ⟨whole,finish⟩:=texEpochMeasuredBankAppend front cap frontSeed frontPaid capPaid 3 0 27 ownsA ownsB first second (by change 0<18*m+2; omega)
  have endEq : y=⟨31,final.tapeA,mid.tapeB,c.headA,c.headB⟩ := by
    change run (phaseSpliceTable front cap (3:Fin 4) (0:Fin 28)) (phaseSpliceOldCfg 28 frontSeed) (frontPaid+capPaid)=_
    rw [finish,←seedEq]
    have state : final.state=27 := capCut.hit
    have headA : final.headA=next.headA := cA
    have headB : final.headB=next.headB := cB
    have tapeB : final.tapeB=next.tapeB := cTape
    change (⟨phaseSpliceNewMode 4 final.state,final.tapeA,final.tapeB,final.headA,final.headB⟩ : Configuration 32 _ _)=_
    rw [state,headA,headB,tapeB,nextA,nextB]
    rfl
  have stop : phaseSpliceNewMode 4 (27:Fin 28)=(31:Fin 32) := by decide
  rw [stop] at whole
  refine ⟨whole,congrArg Configuration.headA endEq,congrArg Configuration.headB endEq,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [endEq]
    exact ⟨ink i hi,(mirrorHeld i hi).1,(mirrorHeld i hi).2⟩
  · intro i hi
    rw [endEq]
    have h:=caps i hi
    change texEpochSlotOneWindowCap (final.tapeA (next.headA+Int.ofNat i))=_ at h
    rw [nextA] at h
    exact h
  · intro z
    rw [endEq]
    have h:=cRaw z
    change stationarySlotOld (by decide : 0<2) (final.tapeA z)=stationarySlotOld (by decide : 0<2) (next.tapeA z) at h
    rw [nextTape] at h
    exact h
  · intro z off
    rw [endEq]
    have h:=cOutside z
    change (∀ i≤6*m,z≠next.headA+Int.ofNat i)→final.tapeA z=next.tapeA z at h
    rw [nextA,nextTape] at h
    exact h off
  · intro z
    rw [endEq]
    exact raw z
  · intro z
    rw [endEq]
    exact guide z
  · intro j hj z
    rw [endEq]
    exact other j hj z
  · intro z off
    rw [endEq]
    exact outside z off

end TwoTapes.Physical.Preparation
