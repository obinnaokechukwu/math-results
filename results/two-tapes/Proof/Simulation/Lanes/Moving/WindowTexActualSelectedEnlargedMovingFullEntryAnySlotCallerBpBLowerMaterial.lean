module
public import WindowTexActualMovingFullEntryAtWHighMaterial
public import WindowTexActualMovingHeaderAndCodeCallerRawBodyMaterial
public import WindowTexActualFirstIngressCallerObserverMaterial
public import WindowTexActualMovingSlotRectGrantMaterial
public import WindowTexActualR6MovingEntrySuffixMaterial
public import WindowTexActualSelectedFirstIngressChildFrameLeasesMaterial
public import WindowTexActualEnlargedMovingSaverIncomingGrantsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real reached selected moving sibling entry. The literal fixed bank reads
the actual installed raw sibling header and writes the actual 4m+1 child record.
Every access is derived from the enlarged parent frame, and the 26-mode seed is
precisely the attained global physical configuration. -/
theorem texActualSelectedEnlargedMovingFullEntryAnySlotCallerBpBLowerMaterial {q p a b k g r:Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (x:Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (s K jSlot:Nat) (positive:0<s) (Kroom:8≤K) (live:jSlot<2^texShortScale s) (A1 Bp:Int)
    (ownsA ownsB writesA writesB:Int→Prop) :
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let blocks:=k+10
    let A2:=A1+Int.ofNat (jSlot*(K*m))
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let Bc:=W+Int.ofNat ((blocks+2)*m)
    let guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    x.headA=A2 → x.headB=W+Int.ofNat (6*m) →
    (∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 → guide (x.tapeB z)=decide (z=Bc-1)) →
    (let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg);
      (∀ i<e,let w:=x.tapeB (Bc+Int.ofNat i);H.token w=true∧H.first w=decide (i=0)∧H.last w=decide (i+1=e)) ∧
      (e=0 → H.token (x.tapeB Bc)=false)) →
    (∀ i≤4*m,texEpochSlotOneWindowCap (x.tapeA (A2+Int.ofNat i))=decide (i=4*m)) →
    (∀ i≤4*m,slotLow (x.tapeA (A2+Int.ofNat i))=decide (i=0)) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((blocks+15)*L) → ownsB z∧writesB z) →
    let c:=phaseSpliceView (0:Fin 2) x
    let gr:=texEpochRecordGuidePos hg
    let H:=texActualLateMovingFullHeaderWriterMaterial hd hr gr
    let seek:=phaseSpliceTable (texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) guide)
      (texOriginalActualMovingCrossToChild (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexFixedArithFullB p b))
      (1:Fin 2) (0:Fin 2)
    let code:=texOriginalActualMovingReturnCodeTable (a:=TexActualSuccessShiftA p a) hr D hg
    let reheader:=texActualMovingReinstallHeaderBranchTableMaterial (a:=TexActualSuccessShiftA p a) hd hr D hg
    let read:=phaseSpliceTable (phaseSpliceTable seek code (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 3))
      reheader (phaseSpliceNewMode 4 (2:Fin 3)) (0:Fin 3)
    let readSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c))
    let d:=((Bc-1)-c.headB).toNat+1+1
    let readPaid:=d+2+max e 1
    let picked:=run read readSeed readPaid
    let n:=4*m+1
    let tailPaid:=n+(n+n)+(if e=0 then 0 else 1+e)
    let paid:=readPaid+tailPaid
    let T:=texActualR6ConcreteMovingEntryTableMaterial hN hw ha hA h0 hc hb hp hB hd hh hr hg D E
    let seed:=phaseSpliceOldCfg 6 (phaseSpliceOldCfg 10 readSeed)
    let y:=run T seed paid
    seed=phaseSpliceView (0:Fin 26) x ∧
    (∀ t<paid,(run T seed t).state≠texOriginalActualMovingPositiveEntryStop∧
      (run T seed t).state≠texOriginalActualMovingZeroEntryStop) ∧
    y.state=(if e=0 then texOriginalActualMovingZeroEntryStop else texOriginalActualMovingPositiveEntryStop) ∧
    y.headA=c.headA ∧ y.headB=Bc ∧ y.tapeA=c.tapeA ∧
    (∀ i≤4*m,∀ j,texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (y.tapeB (Bc+Int.ofNat e+Int.ofNat i))) j=
      texEpochIncomingSlotDatum hp E (c.tapeA (c.headA+Int.ofNat i)) j) ∧
    (∀ i≤4*m,texEpochRecordLeftRead hg (y.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) ∧
    (∀ i≤4*m,∀ j,texEpochLaneGuideRead D hg (y.tapeB (Bc+Int.ofNat e+Int.ofNat i)) j=false) ∧
    (∀ i≤4*m,stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (y.tapeB (Bc+Int.ofNat e+Int.ofNat i))))))=if i=4*m then (1:Fin 2) else 0) ∧
    (∀ i≤4*m,let w:=stationarySlotOld gr (y.tapeB (Bc+Int.ofNat e+Int.ofNat i))
      let old:=stationarySlotOld gr (picked.tapeB (Bc+Int.ofNat e+Int.ofNat i))
      unitRulerBits w=unitRulerBits old ∧ unitRulerBits (unitRulerOld hr w)=unitRulerBits (unitRulerOld hr old) ∧
      unitRulerBits (unitRulerOld hh (unitRulerOld hr w))=unitRulerBits (unitRulerOld hh (unitRulerOld hr old))) ∧
    (∀ z,(∀ i≤4*m,z≠Bc+Int.ofNat e+Int.ofNat i) → y.tapeB z=picked.tapeB z) ∧
    (∀ z,z<Bc-1 → picked.tapeB z=c.tapeB z) ∧
    unitRulerBits (stationarySlotOld gr (picked.tapeB (Bc-1)))=(2:Fin 4) ∧
    (∀ i<e,let w:=picked.tapeB (Bc+Int.ofNat i);H.token w=true∧H.first w=decide (i=0)∧H.last w=decide (i+1=e)) ∧
    (e=0 → H.token (picked.tapeB Bc)=false) ∧
    (∀ t≤paid,ownsA (run T seed t).headA∧ownsB (run T seed t).headB) ∧
    (∀ j,texEpochLaneGuideRead D hg (y.tapeB (Bc-1)) j=false) ∧
    (∀ z,z<Bc-1 → y.tapeB z=x.tapeB z) ∧
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (y.tapeB (Bc-1))=
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (x.tapeB (Bc-1)) ∧
    (∀ t≤paid,W≤(run T seed t).headB) :=by
  intro L e m blocks A2 W Bc guide slotLow atA atB tags header cap low aRect bRect
    c gr H seek code reheader read readSeed d readPaid picked n tailPaid paid T seed y
  obtain ⟨mp,fit,_firstLease,bLease,_signFit,saveFit⟩:=
    texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  have aLease:=texActualMovingSlotRectGrantMaterial s K jSlot Kroom live A1 ownsA writesA aRect
  have bRoom:s+4*L+1+(blocks+2)*m≤(blocks+15)*L:=by
    have mL:m≤L:=by
      have h:2*m≤L:=fit
      omega
    have sL:s≤L:=Nat.le_of_lt Nat.lt_two_pow_self
    have mul:=Nat.mul_le_mul_left (blocks+2) mL
    have wide:(blocks+15)*L=(blocks+2)*L+13*L:=by rw [show blocks+15=blocks+2+13 by omega,Nat.add_mul]
    omega
  have frame:=texActualSelectedFirstIngressChildFrameLeasesMaterial s blocks K positive Kroom A1 Bp ownsA ownsB writesA writesB
    bRoom aRect bRect
  have layout:Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m):=by
    dsimp only [Bc,W]
    have hc:Int.ofNat (4*L+1+(blocks+2)*m)=Int.ofNat (4*L+1)+Int.ofNat ((blocks+2)*m):=(Int.ofNat_add_ofNat _ _).symm
    rw [hc]
    omega
  have headA:c.headA=A2:=atA
  have headB:c.headB=W+Int.ofNat (6*m):=atB
  have room:c.headB≤Bc-1:=by
    rw [headB]
    have less:W+Int.ofNat (6*m)≤W+Int.ofNat (8*m):=Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) _
    exact less.trans saveFit
  have bHeader (i:Nat)(hi:i≤e):ownsB (Bc+Int.ofNat i)∧writesB (Bc+Int.ofNat i):=by
    rw [layout]
    exact frame.2.2.1 i hi
  have deposit (i:Nat)(hi:i≤4*m):ownsB (Bc+Int.ofNat e+Int.ofNat i)∧writesB (Bc+Int.ofNat e+Int.ofNat i):=by
    rw [layout]
    exact frame.2.2.2.1 i hi
  have corridor (z:Int)(lo:c.headB≤z)(hi:z≤Bc):ownsB z:=by
    by_cases last:z=Bc
    · rw [last]
      have h:ownsB (Bc+Int.ofNat 0):=(bHeader 0 (Nat.zero_le _)).1
      change ownsB (Bc+(0:Int)) at h
      rw [Int.add_zero] at h
      exact h
    · have wlo:W≤c.headB:=by rw [headB]; exact Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
      have bound:z≤Bc-1:=by omega
      exact (bLease z (wlo.trans lo) bound).1
  have codeGrant:writesB (Bc-1):=by rw [layout]; exact frame.2.1.2
  have park:ownsA c.headA:=by
    rw [headA]
    have h:ownsA (A2+Int.ofNat 0):=(aLease 0 (Nat.zero_le _)).1
    change ownsA (A2+(0:Int)) at h
    rw [Int.add_zero] at h
    exact h
  have wBefore:W≤Bc:=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
  have wAt:W≤c.headB:=by rw [headB]; exact Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
  have actual:=texActualMovingFullEntryAtWHighMaterial hp hd hh hr hg D E guide slotLow c rfl W Bc m blocks e headB rfl room
    (by rw [headB]; exact tags) header (by rw [headA]; exact cap) (by rw [headA]; exact low)
    ownsA (fun z=>ownsB z∧W≤z) writesB park
    (fun z lo hi=>⟨corridor z lo hi,wAt.trans lo⟩) codeGrant
    (fun i hi=>⟨(bHeader i hi).1,wBefore.trans (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))⟩)
    (fun i hi=>(bHeader i (by omega)).2) (by rw [headA]; exact fun i hi=>(aLease i hi).1)
    (fun i hi=>⟨⟨(deposit i hi).1,wBefore.trans
        ((Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le e))).trans
          (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le i))))⟩,(deposit i hi).2⟩)
  have readMeasured:=texActualMovingHeaderAndCodeCallerRawBodyMaterial hd hr D hg guide c rfl W Bc m blocks e headB rfl room
    (by rw [headB]; exact tags) header ownsA ownsB writesB park corridor codeGrant
    (fun i hi=>(bHeader i hi).1) (fun i hi=>(bHeader i (by omega)).2)
  obtain ⟨early,mode,aa,bb,ta,columns,leftChart,guides,endChart,rawHeld,exterior,readExterior,opcode,headerPos,headerZero,visits⟩:=actual
  have off (z:Int)(hz:z<Bc):∀ i≤4*m,z≠Bc+Int.ofNat e+Int.ofNat i:=by
    intro i hi
    have en:0≤Int.ofNat e:=Int.natCast_nonneg _
    have inn:0≤Int.ofNat i:=Int.natCast_nonneg _
    omega
  refine ⟨rfl,early,mode,aa,bb,ta,columns,leftChart,guides,endChart,rawHeld,exterior,readExterior,opcode,headerPos,headerZero,fun t ht=>⟨(visits t ht).1,(visits t ht).2.1⟩,?_,?_,?_,fun t ht=>(visits t ht).2.2⟩
  · intro j
    have same:y.tapeB (Bc-1)=picked.tapeB (Bc-1):=exterior (Bc-1) (off (Bc-1) (by omega))
    rw [same]
    exact readMeasured.2.2.2.2.2.2.1 j
  · intro z hz
    have same:y.tapeB z=picked.tapeB z:=exterior z (off z (by omega))
    exact same.trans (readExterior z hz)
  · have same:y.tapeB (Bc-1)=picked.tapeB (Bc-1):=exterior (Bc-1) (off (Bc-1) (by omega))
    have body:unitRulerOld hr (stationarySlotOld gr (picked.tapeB (Bc-1)))=
        unitRulerOld hr (stationarySlotOld gr (x.tapeB (Bc-1))):=readMeasured.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [same]
    exact texActualSelectedBpReadOfHeaderBodyEqMaterial hg h0 hc hb hp hB hd hr _ _ (congrArg (texHeaderBody hd) body)

end TwoTapes.Physical.Preparation
