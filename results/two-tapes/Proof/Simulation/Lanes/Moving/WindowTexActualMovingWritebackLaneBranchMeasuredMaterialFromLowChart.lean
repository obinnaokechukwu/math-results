module
public import WindowTexOriginalActualMovingWritebackStartsEmission
public import WindowTexOriginalResumeNextSlotLowFromActualPaintedFrameFromLowChart
import Lean.Elab.Tactic.Omega
public import WindowTexActualMovingWritebackLaneFirst19Material
public import WindowTexActualMovingWritebackLaneBranchMeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texOriginalActualMovingWritebackStartsEmissionFromLowChart {a b r k : Nat}
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (low : Fin a → Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (A1 D0 W S trail : Int) (L K m slots : Nat) (mp : 0<m) (kp : 0<K) (slotsPos : 1<slots)
    (atA : c.headA=A1) (atB : c.headB=S) (layout : W=D0+Int.ofNat (4*L)+1) (Sbound:W≤S)
    (trailRange : D0≤trail∧trail≤D0+Int.ofNat (4*L))
    (windowLeft : ∀ z,W≤z → z≤S → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (stationLeft : ∀ z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=D0))
    (trailChart : ∀ z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=trail))
    (chart:∀ i<slots,∀ t<K*m,low (c.tapeA (A1+Int.ofNat (i*(K*m)+t)))=decide (t=0))
    (ownsA ownsB : Int → Prop)
    (leaseA : ∀ i<slots,∀ t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (leaseB : ∀ z,D0≤z → z≤S → ownsB z) :
    let seekW:=taggedSeekTable .b .reverse (fun _ : Fin a=>false) (texEpochRecordLeftRead hg)
    let cross:=texOriginalActualRetainedLeaveLocalWLeft (a:=a) (b:=TexEpochRecordGuideSize r*b)
    let seekTrail:=taggedSeekTable .b .forward (fun _ : Fin a=>false) (fun w=>texEpochLaneGuideRead D hg w lane.castSucc)
    let p4:=phaseSpliceTable seekW cross (1:Fin 2) (0:Fin 2)
    let p6:=phaseSpliceTable p4 seekW (3:Fin 4) 0
    let p8:=phaseSpliceTable p6 seekTrail (5:Fin 6) 0
    let T:=phaseSpliceTable p8 (texOriginalResumeNextSlotLowTable low) (7:Fin 8) (0:Fin 3)
    let seed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    let paid:=(S-W).toNat+1+1+(4*L+1)+((trail-D0).toNat+1)+(1+K*m)
    ReadOnlyBankRun T seed paid (10:Fin 11) (A1+Int.ofNat (K*m)) trail ownsA ownsB := by
  intro seekW cross seekTrail p4 p6 p8 T seed paid
  have width:0<K*m:=Nat.mul_pos kp mp
  have park:ownsA c.headA:=by rw [atA]; simpa using leaseA 0 (by omega) 0 width
  have parkA:ownsA A1:=atA ▸ park
  let H:=D0+Int.ofNat (4*L)
  have highNonneg : (0:Int)≤Int.ofNat (4*L):=Int.ofNat_le.mpr (Nat.zero_le _)
  have exactW:W=H+1:=layout
  have highLo:D0≤H:=by change D0≤D0+Int.ofNat (4*L); omega
  have highHi:H≤S:=by omega
  have wallLo:D0≤W:=by omega
  have first:=texOriginalActualRetainedParkedBReverse (texEpochRecordLeftRead hg) c entry W (by rw [atB]; exact Sbound)
    (by rw [atB]; exact windowLeft) ownsA ownsB park (fun z lo hi=>leaseB z (wallLo.trans lo) (atB ▸ hi))
  rw [atA,atB] at first
  let x : Configuration 2 a _:=⟨0,c.tapeA,c.tapeB,A1,W⟩
  have echo {d : Nat}(tape : Int → Fin d)(z : Int):overwrite tape z (tape z)=tape:=by funext i; by_cases eq:i=z <;> simp [overwrite,eq]
  have leftEnd:run cross x 1=⟨1,c.tapeA,c.tapeB,A1,H⟩:=by
    change step cross x=_
    unfold step
    dsimp [cross,x,texOriginalActualRetainedLeaveLocalWLeft]
    rw [echo,echo]
    change (⟨1,c.tapeA,c.tapeB,A1+0,W+(-1)⟩ : Configuration 2 a (TexEpochRecordGuideSize r*b))=⟨1,c.tapeA,c.tapeB,A1,H⟩
    rw [Int.add_zero,show W+(-1)=H by omega]
  have leftRun:ReadOnlyBankRun cross x 1 1 A1 H ownsA ownsB:=by
    refine ⟨?_,leftEnd,?_⟩
    · intro t ht
      have e:t=0:=by omega
      subst t
      change (0:Fin 2)≠1
      decide
    · intro t ht; rcases (show t=0∨t=1 by omega) with rfl|rfl
      · exact ⟨parkA,leaseB _ wallLo Sbound⟩
      · rw [leftEnd]; exact ⟨parkA,leaseB _ highLo highHi⟩
  have p4run:=readOnlyBankAppend seekW cross c ((S-W).toNat+1) 1 (1:Fin 2) (0:Fin 2) (1:Fin 2)
    A1 W A1 H ownsA ownsB first leftRun (by decide)
  let z : Configuration 2 a _:=⟨0,c.tapeA,c.tapeB,A1,H⟩
  have stationSeek:=texOriginalActualRetainedParkedBReverse (texEpochRecordLeftRead hg) z rfl D0 highLo
    stationLeft ownsA ownsB parkA (fun v lo hi=>leaseB v lo (hi.trans highHi))
  have time:(H-D0).toNat+1=4*L+1:=by
    have eq:H-D0=Int.ofNat (4*L):=by change D0+Int.ofNat (4*L)-D0=_; omega
    rw [eq,show (Int.ofNat (4*L)).toNat=4*L from Int.toNat_natCast (4*L)]
  rw [time] at stationSeek
  have p6run:=readOnlyBankAppend p4 seekW (phaseSpliceOldCfg 2 c) ((S-W).toNat+1+1) (4*L+1)
    (3:Fin 4) (0:Fin 2) (1:Fin 2) A1 H A1 D0 ownsA ownsB p4run stationSeek (Nat.succ_pos _)
  let s : Configuration 2 a _:=⟨0,c.tapeA,c.tapeB,A1,D0⟩
  have trailing:=texOriginalRetainedActualParentRight (fun w=>texEpochLaneGuideRead D hg w lane.castSucc) s rfl trail trailRange.1
    (fun v lo hi=>trailChart v lo (hi.trans trailRange.2)) ownsA ownsB parkA
    (fun v lo hi=>leaseB v lo (hi.trans (trailRange.2.trans highHi)))
  have trailTable : seekTrail=texOriginalRetainedSeekParentRight (a:=a) (fun w=>texEpochLaneGuideRead D hg w lane.castSucc):=by
    funext q x y
    unfold seekTrail taggedSeekTable texOriginalRetainedSeekParentRight
    by_cases active:q=0
    · simp only [active,ite_true]
      change (if texEpochLaneGuideRead D hg y lane.castSucc=true then (⟨1,x,y,.stay,.stay⟩ : Instruction 2 a (TexEpochRecordGuideSize r*b)) else ⟨0,x,y,.stay,.right⟩)=
        ⟨if texEpochLaneGuideRead D hg y lane.castSucc then 1 else 0,x,y,.stay,if texEpochLaneGuideRead D hg y lane.castSucc then .stay else .right⟩
      cases texEpochLaneGuideRead D hg y lane.castSucc <;> rfl
    · simp only [active,ite_false]
  rw [←trailTable] at trailing
  have trailExact:ReadOnlyBankRun seekTrail s ((trail-D0).toNat+1) 1 A1 trail ownsA ownsB:=trailing
  have p8run:=readOnlyBankAppend p6 seekTrail (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    ((S-W).toNat+1+1+(4*L+1)) ((trail-D0).toNat+1) (5:Fin 6) (0:Fin 2) (1:Fin 2)
    A1 D0 A1 trail ownsA ownsB p6run trailExact (Nat.succ_pos _)
  let v : Configuration 3 a _:=⟨0,c.tapeA,c.tapeB,A1,trail⟩
  have next:=texOriginalResumeNextSlotLowFromActualPaintedFrameFromLowChart K m slots 0 width slotsPos A1 c
    low chart v rfl (by simp [v]) (fun _=>rfl) ownsA ownsB leaseA
    (leaseB trail trailRange.1 (trailRange.2.trans highHi))
  have nextExact:ReadOnlyBankRun (texOriginalResumeNextSlotLowTable low) v (1+K*m) 2 (A1+Int.ofNat (K*m)) trail ownsA ownsB:=by
    simpa only [Nat.zero_add,Nat.one_mul] using next
  exact readOnlyBankAppend p8 (texOriginalResumeNextSlotLowTable low)
    (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    ((S-W).toNat+1+1+(4*L+1)+((trail-D0).toNat+1)) (1+K*m) (7:Fin 8) (0:Fin 3) (2:Fin 3)
    A1 trail (A1+Int.ofNat (K*m)) trail ownsA ownsB p8run nextExact (by omega)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingWritebackLaneFirst19MaterialFromLowChart {p a b k g r : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry:c.state=0) (A1 D0 W S trail : Int) (L K m slots n : Nat)
    (mp:0<m) (kp:0<K) (stopLive:1+n<slots)
    (atA:c.headA=A1) (atB:c.headB=S) (layout:W=D0+Int.ofNat (4*L)+1) (Sbound:W+Int.ofNat (6*m)≤S)
    (counts:Nat → Nat) (countLe:∀i<n,counts i≤m)
    (chart:TexActualMovingPostParentLowChartMaterial A1 slots K m
      (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))) c)
    (flags:∀i≤n,texEpochSlotOneWindowCap (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=n))
    (short:∀i<n,∀t<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
      (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)))=decide (t+1=m))
    (valid:∀i<n,∀t<m,(texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).2=decide (t<counts i))
    (wLeft:∀z,W≤z → z≤S → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (sLeft:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=D0))
    (trailChart:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=trail))
    (inside:∀d≤texOriginalActualEmittedCount counts n+6*m,D0≤texWindowTemplateBAddress reverse trail d∧
      texWindowTemplateBAddress reverse trail d≤D0+Int.ofNat (4*L))
    (ownsA ownsB writesB:Int → Prop)
    (leaseA:∀i<slots,∀t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (leaseB:∀z,D0≤z → z≤S → ownsB z)
    (grant:∀d≤texOriginalActualEmittedCount counts n+6*m,writesB (texWindowTemplateBAddress reverse trail d)) :
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let low:=fun w=>rulerLowBit (unitRulerBits (nav w))
    let shortHigh:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
    let flag:=texEpochSlotOneWindowCap (p:=p) (a:=a)
    let windowLeft:=texEpochRecordLeftRead (b:=TexOriginalSharedFrameB p b) hg
    let trailing:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
    let seekW:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) windowLeft
    let crossL:=texOriginalActualRetainedLeaveLocalWLeft (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let seekTrail:=taggedSeekTable .b .forward (fun _ : Fin (TexActualSuccessShiftA p a)=>false) trailing
    let p4:=phaseSpliceTable seekW crossL (1:Fin 2) (0:Fin 2)
    let p6:=phaseSpliceTable p4 seekW (3:Fin 4) 0
    let p8:=phaseSpliceTable p6 seekTrail (5:Fin 6) 0
    let p11:=phaseSpliceTable p8 (texOriginalResumeNextSlotLowTable low) (7:Fin 8) (0:Fin 3)
    let cycle:=texOriginalActualEmittedWriteTailTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr (texEpochRecordGuidePos hg) E lane (texWindowTemplateBMotion reverse) low shortHigh
    let emit:=texOriginalActualEmittedGateTable cycle texOriginalActualEmittedWriteTailDone flag
    let T:=phaseSpliceTable p11 emit (10:Fin 11) (0:Fin 8)
    let prePaid:=(S-W).toNat+1+1+(4*L+1)+((trail-D0).toNat+1)+(1+K*m)
    let emitPaid:=n*(K*m+3)+1
    let C:=texOriginalActualEmittedCount counts n
    let edgeAt:=texWindowTemplateBAddress reverse trail C
    let paid:=prePaid+emitPaid
    let localSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    let seed:=phaseSpliceOldCfg 8 localSeed
    let y:=run T seed paid
    let word:=fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=12 ∧
    y.headA=A1+Int.ofNat ((1+n)*(K*m)) ∧ y.headB=edgeAt ∧ y.tapeA=c.tapeA ∧
    (∀ i<n,∀ t<counts i,word (y.tapeB (texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts i+t))) lane=
      ((texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).1,false)) ∧
    (∀ j≠lane,∀ z,word (y.tapeB z) j=word (c.tapeB z) j) ∧
    (∀ z,(∀ d<C,z≠texWindowTemplateBAddress reverse trail d) → y.tapeB z=c.tapeB z) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) := by
  intro nav low shortHigh flag windowLeft trailing seekW crossL seekTrail p4 p6 p8 p11 cycle emit T prePaid emitPaid C edgeAt paid localSeed seed y word
  have dirLive:texWindowTemplateBMotion reverse≠Motion.stay:=by cases reverse <;> decide
  have signed (z:Int)(d:Nat):signedRulerAddress z (texWindowTemplateBMotion reverse) d=texWindowTemplateBAddress reverse z d:=by
    cases reverse
    · simp [signedRulerAddress,texWindowTemplateBMotion,texWindowTemplateBAddress,Motion.delta]
    · simp [signedRulerAddress,texWindowTemplateBMotion,texWindowTemplateBAddress,Motion.delta]
      omega
  have zero:texWindowTemplateBAddress reverse trail 0=trail:=by cases reverse <;> simp [texWindowTemplateBAddress]
  have trailRange:D0≤trail∧trail≤D0+Int.ofNat (4*L):=by
    have h:=inside 0 (Nat.zero_le _)
    rwa [zero] at h
  have nn:(0:Int)≤Int.ofNat (6*m):=Int.ofNat_le.mpr (Nat.zero_le _)
  have wallLe:W≤S:=by omega
  have highLe:D0+Int.ofNat (4*L)≤S:=by omega
  have pre:=texOriginalActualMovingWritebackStartsEmissionFromLowChart D hg lane low c entry A1 D0 W S trail L K m slots mp kp
    (by omega) atA atB layout wallLe trailRange wLeft sLeft trailChart
    chart ownsA ownsB leaseA leaseB
  let first:Configuration 11 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b):=⟨10,c.tapeA,c.tapeB,A1+Int.ofNat (K*m),trail⟩
  have preEarliest:∀ t<prePaid,(run p11 localSeed t).state≠10:=pre.1
  have preEnd:run p11 localSeed prePaid=first:=pre.2.1
  have preRun:TexOriginalMeasuredWriteBank p11 localSeed prePaid first ownsA ownsB:=⟨preEarliest,preEnd,pre.2.2⟩
  let x:=phaseSpliceView (0:Fin 8) first
  have sameA:x.tapeA=c.tapeA:=rfl
  have sameB:x.tapeB=c.tapeB:=rfl
  have xA:x.headA=A1+Int.ofNat (1*(K*m)):=by
    change A1+Int.ofNat (K*m)=_
    rw [Nat.one_mul]
  have xB:x.headB=trail:=rfl
  have chartX:TexActualMovingPostParentLowChartMaterial A1 slots K m low x:=by
    intro i hi t ht
    rw [sameA]
    exact chart i hi t ht
  have own(d:Nat)(hi:d≤C):ownsB (signedRulerAddress x.headB (texWindowTemplateBMotion reverse) d):=by
    rw [xB,signed]
    have h:=inside d (hi.trans (Nat.le_add_right _ _))
    exact leaseB _ h.1 (h.2.trans highLe)
  have write(d:Nat)(hi:d<C):writesB (signedRulerAddress x.headB (texWindowTemplateBMotion reverse) d):=by
    rw [xB,signed]
    exact grant d (hi.le.trans (Nat.le_add_right _ _))
  obtain ⟨ee,em,ea,eb,eHeld,eWritten,eOutside,eVisit⟩:=
    texOriginalActualEmittedRuntimeMeasured hp hd hh hr (texEpochRecordGuidePos hg) E lane (texWindowTemplateBMotion reverse)
      dirLive low shortHigh flag x rfl A1 slots 1 n K m mp kp stopLive xA chartX counts countLe
      (by rw [sameA]; exact flags) (by rw [sameA]; exact short) (by rw [sameA]; exact valid)
      ownsA ownsB writesB leaseA own write
  let eOut:=run emit x emitPaid
  have eMode:eOut.state=1:=em
  have measuredE:TexOriginalMeasuredWriteBank emit x emitPaid eOut ownsA ownsB:=⟨by rw [eMode]; exact ee,rfl,eVisit⟩
  have joined:=texOriginalMeasuredWriteBankAppend p11 emit localSeed first (0:Fin 8) eOut prePaid emitPaid (by dsimp [emitPaid]; omega)
    ownsA ownsB preRun measuredE
  rw [show first.state=10 from rfl] at joined
  have pose:y=phaseSpliceNewCfg 11 eOut:=joined.atStop
  have eA:eOut.headA=A1+Int.ofNat ((1+n)*(K*m)):=ea
  have eB:eOut.headB=edgeAt:=by
    have h:eOut.headB=signedRulerAddress x.headB (texWindowTemplateBMotion reverse) C:=eb
    rw [xB,signed] at h
    exact h
  have eTape:eOut.tapeA=c.tapeA:=eHeld.trans sameA
  have decoded:=texOriginalActualEmittedRuntimeDecodedFields hp hd hh hr (texEpochRecordGuidePos hg) E lane
    (texWindowTemplateBMotion reverse) x eOut A1 1 n K m counts eWritten eOutside
  have mirror:=texActualEmittedRuntimeMirrorFieldsMaterial hp hd hh hr (texEpochRecordGuidePos hg) E lane
    (texWindowTemplateBMotion reverse) x eOut A1 1 n K m counts eWritten eOutside
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]; exact joined
  · rw [pose]; exact congrArg (phaseSpliceNewMode 11) eMode
  · rw [pose]; exact eA
  · rw [pose]; exact eB
  · rw [pose]; exact eTape
  · intro i hi t ht
    rw [pose]
    have h:word (eOut.tapeB (signedRulerAddress x.headB (texWindowTemplateBMotion reverse) (texOriginalActualEmittedCount counts i+t))) lane=
      ((texEpochIncomingSlotDatum hp E (x.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).1,false):=decoded.1 i hi t ht
    rw [xB,signed,sameA] at h
    exact h
  · intro j hj v
    rw [pose]
    exact (decoded.2.1 v j hj).trans (by rw [sameB]; rfl)
  · intro v away
    rw [pose]
    exact (eOutside v (fun d hd=>by rw [xB,signed]; exact away d hd)).trans (congrFun sameB v)
  · intro v
    rw [pose]
    exact (decoded.2.2 v).trans (by rw [sameB])
  · intro v
    rw [pose]
    exact (mirror v).trans (by rw [sameB])

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingWritebackLaneBranchMeasuredMaterialFromLowChart {p a b k g r : Nat}
    (h0:0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry:c.state=0) (A1 D0 W S trail : Int) (L K m slots n : Nat)
    (mp:0<m) (kp:0<K) (stopLive:1+n<slots)
    (atA:c.headA=A1) (atB:c.headB=S) (layout:W=D0+Int.ofNat (4*L)+1) (Sbound:W+Int.ofNat (6*m)≤S)
    (counts:Nat → Nat) (countLe:∀i<n,counts i≤m)
    (chart:TexActualMovingPostParentLowChartMaterial A1 slots K m
      (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))) c)
    (flags:∀i≤n,texEpochSlotOneWindowCap (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=n))
    (short:∀i<n,∀t<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
      (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)))=decide (t+1=m))
    (valid:∀i<n,∀t<m,(texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).2=decide (t<counts i))
    (cap:∀i≤6*m,texEpochSlotOneWindowCap (c.tapeA (A1+Int.ofNat i))=decide (i=6*m))
    (home:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) →
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (c.tapeA z)=decide (z=A1))
    (wLeft:∀z,W≤z → z≤S → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (sLeft:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=D0))
    (wWall:∀z,W≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (clear:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=false)
    (trailChart:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=trail))
    (inside:∀d≤texOriginalActualEmittedCount counts n+6*m,D0≤texWindowTemplateBAddress reverse trail d∧
      texWindowTemplateBAddress reverse trail d≤D0+Int.ofNat (4*L))
    (ownsA ownsB writesA writesB:Int → Prop)
    (leaseA:∀i<slots,∀t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (homeLease:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) → ownsA z)
    (stageGrant:∀i≤6*m,writesA (A1+Int.ofNat i))
    (leaseB:∀z,D0≤z → z≤S → ownsB z)
    (grant:∀d≤texOriginalActualEmittedCount counts n+6*m,writesB (texWindowTemplateBAddress reverse trail d)) :
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let low:=fun w=>rulerLowBit (unitRulerBits (nav w))
    let origin:=texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
    let shortHigh:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
    let flag:=texEpochSlotOneWindowCap (p:=p) (a:=a)
    let windowLeft:=texEpochRecordLeftRead (b:=TexOriginalSharedFrameB p b) hg
    let trailing:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
    let edge:=fun w=>texEpochLaneGuideRead D hg w (Fin.last k)
    let seekW:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) windowLeft
    let crossL:=texOriginalActualRetainedLeaveLocalWLeft (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let crossR:=texOriginalActualRetainedLeaveStationaryEdge (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let seekTrail:=taggedSeekTable .b .forward (fun _ : Fin (TexActualSuccessShiftA p a)=>false) trailing
    let p4:=phaseSpliceTable seekW crossL (1:Fin 2) (0:Fin 2)
    let p6:=phaseSpliceTable p4 seekW (3:Fin 4) 0
    let p8:=phaseSpliceTable p6 seekTrail (5:Fin 6) 0
    let p11:=phaseSpliceTable p8 (texOriginalResumeNextSlotLowTable low) (7:Fin 8) (0:Fin 3)
    let cycle:=texOriginalActualEmittedWriteTailTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr (texEpochRecordGuidePos hg) E lane (texWindowTemplateBMotion reverse) low shortHigh
    let emit:=texOriginalActualEmittedGateTable cycle texOriginalActualEmittedWriteTailDone flag
    let stamp:=texOriginalActualStationaryEdgeTable (a:=TexActualSuccessShiftA p a) D hg true
    let homeA:=taggedSeekTable .a .reverse origin (fun _ : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>false)
    let seekWL:=taggedSeekTable .b .forward (fun _ : Fin (TexActualSuccessShiftA p a)=>false) windowLeft
    let findW:=phaseSpliceTable (phaseSpliceTable homeA crossR (1:Fin 2) (0:Fin 2)) seekWL (3:Fin 4) (0:Fin 2)
    let capture:=texActualDetectorSignedCaptureTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr E lane hg false texEpochSlotOneWindowCap
    let rewind:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) origin .left .stay false
    let prepare:=phaseSpliceTable capture rewind (1:Fin 2) (0:Fin 2)
    let findEdge:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) edge
    let returnBank:=phaseSpliceTable (phaseSpliceTable seekW crossL (1:Fin 2) (0:Fin 2)) findEdge (3:Fin 4) (0:Fin 2)
    let prepReturn:=phaseSpliceTable prepare returnBank (3:Fin 4) (0:Fin 6)
    let deposit:=texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg reverse
    let retained:=phaseSpliceTable prepReturn deposit (9:Fin 10) (0:Fin 2)
    let consume:=phaseSpliceTable (texOriginalActualRetainedEdgeRewindTable (a:=TexActualSuccessShiftA p a) edge reverse)
      (texOriginalActualStationaryEdgeTable (a:=TexActualSuccessShiftA p a) D hg false) (1:Fin 2) (0:Fin 2)
    let wallSeek:=texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) edge
    let _p19:=phaseSpliceTable p11 emit (10:Fin 11) (0:Fin 8)
    let p8t:=phaseSpliceTable stamp findW (1:Fin 2) (0:Fin 6)
    let p20t:=phaseSpliceTable p8t retained (7:Fin 8) (0:Fin 12)
    let p24t:=phaseSpliceTable p20t consume (19:Fin 20) (0:Fin 4)
    let p30t:=phaseSpliceTable p24t findW (23:Fin 24) (0:Fin 6)
    let _tail:=phaseSpliceTable p30t wallSeek (29:Fin 30) (0:Fin 2)
    let T:=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane reverse
    let prePaid:=(S-W).toNat+1+1+(4*L+1)+((trail-D0).toNat+1)+(1+K*m)
    let emitPaid:=n*(K*m+3)+1
    let C:=texOriginalActualEmittedCount counts n
    let edgeAt:=texWindowTemplateBAddress reverse trail C
    let aPaid:=(A1+Int.ofNat ((1+n)*(K*m))-A1).toNat+1+1+((W-(edgeAt+1)).toNat+1)
    let rPaid:=(6*m+1)+(6*m+1)+((6*m+1)+1+((D0+Int.ofNat (4*L)-edgeAt).toNat+1))+(6*m+1)
    let fPaid:=6*m+1+1+((W-(edgeAt+1)).toNat+1)
    let tailPaid:=1+aPaid+rPaid+(6*m+1+1)+fPaid+(6*m+1)
    let paid:=prePaid+emitPaid+tailPaid
    let localSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    let seed:=phaseSpliceOldCfg 32 (phaseSpliceOldCfg 8 localSeed)
    let y:=run T seed paid
    let word:=fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=50 ∧ y.headA=A1 ∧ y.headB=W+Int.ofNat (6*m) ∧
    (∀i<n,∀t<counts i,word (y.tapeB (texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts i+t))) lane=
        ((texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).1,false)) ∧
    (∀i≤6*m,word (y.tapeB (texWindowTemplateBAddress reverse edgeAt i)) lane=word (c.tapeB (W+Int.ofNat i)) lane) ∧
    (∀j≠lane,∀z,word (y.tapeB z) j=word (c.tapeB z) j) ∧
    (∀z,(∀d≤C+6*m,z≠texWindowTemplateBAddress reverse trail d) → y.tapeB z=c.tapeB z) ∧
    (∀z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
        texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀z,(∀i≤6*m,z≠A1+Int.ofNat i) → y.tapeA z=c.tapeA z) := by
  intro nav low origin shortHigh flag windowLeft trailing edge seekW crossL crossR seekTrail p4 p6 p8 p11 cycle emit stamp homeA seekWL findW capture rewind prepare findEdge returnBank prepReturn deposit retained consume wallSeek p19 p8t p20t p24t p30t tail T prePaid emitPaid C edgeAt aPaid rPaid fPaid tailPaid paid localSeed seed y word
  obtain ⟨midRun,midMode,midA,midB,midHeld,midData,midOther,midOutside,midPayload,midMirror⟩:=
    texActualMovingWritebackLaneFirst19MaterialFromLowChart hN hw ha hA hp hd hh hr hg D E lane reverse c entry A1 D0 W S trail L K m slots n
      mp kp stopLive atA atB layout Sbound counts countLe chart flags short valid wLeft sLeft trailChart inside ownsA ownsB writesB leaseA leaseB grant
  let mid:=run p19 (phaseSpliceOldCfg 8 localSeed) (prePaid+emitPaid)
  let z:=phaseSpliceView (0:Fin 2) mid
  have zA:z.headA=A1+Int.ofNat ((1+n)*(K*m)):=midA
  have zB:z.headB=edgeAt:=midB
  have zHeld:z.tapeA=c.tapeA:=midHeld
  have zPayload(v:Int):stationarySlotPayload (texEpochRecordGuidePos hg) (z.tapeB v)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB v):=midPayload v
  have ta:=texActualMovingWritebackTailAfter19Material h0 hN hw ha hA hp hd hh hr hg D E lane reverse
    z rfl c A1 D0 W S trail L m K n mp counts layout Sbound zA zB zHeld zPayload inside
    home cap wLeft sLeft wWall clear ownsA ownsB writesA writesB homeLease stageGrant leaseB grant
  rw [zA,zB] at ta
  obtain ⟨tailRun,tailMode,tailA,tailB,tailData,tailOther,tailOutside,tailMirror,tailPayload,tailProtect,tailOutsideA⟩:=ta
  let out:=run tail (phaseSpliceView (0:Fin 32) mid) tailPaid
  have firstMeasured:TexOriginalMeasuredWriteBank p19 (phaseSpliceOldCfg 8 localSeed) (prePaid+emitPaid) mid ownsA ownsB:=midRun
  have lastMeasured:TexOriginalMeasuredWriteBank tail (phaseSpliceView (0:Fin 32) mid) tailPaid out ownsA ownsB:=tailRun
  have positive:0<tailPaid:=by dsimp [tailPaid]; omega
  have joined:=texOriginalMeasuredWriteBankAppend p19 tail (phaseSpliceOldCfg 8 localSeed) mid
    (0:Fin 32) out (prePaid+emitPaid) tailPaid positive ownsA ownsB firstMeasured lastMeasured
  have modeMid:mid.state=(12:Fin 19):=midMode
  rw [modeMid] at joined
  have actualT:T=phaseSpliceTable p19 tail (12:Fin 19) (0:Fin 32):=
    texActualMovingWritebackLane51AssociationMaterial p19 stamp findW retained consume findW wallSeek
  rw [←actualT] at joined
  have pose:y=phaseSpliceNewCfg 19 out:=joined.atStop
  let glyphAt:=fun i t=>(texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).1
  have fields:=texActualMovingWritebackLane51BFieldsMaterial reverse trail D0 W L m n counts lane word glyphAt c.tapeB mid.tapeB out.tapeB layout inside
    midData midOther midOutside tailData tailOther tailOutside
  have mHeld:mid.tapeA=c.tapeA:=midHeld
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]
    exact joined
  · rw [pose]
    exact congrArg (phaseSpliceNewMode 19) tailMode
  · rw [pose]
    exact tailA
  · rw [pose]
    exact tailB
  · intro i hi t ht
    rw [pose]
    exact fields.1 i hi t ht
  · intro i hi
    rw [pose]
    exact fields.2.1 i hi
  · intro j hj v
    rw [pose]
    exact fields.2.2.1 j hj v
  · intro v hv
    rw [pose]
    exact fields.2.2.2 v hv
  · intro v
    rw [pose]
    exact (tailPayload v).trans (midPayload v)
  · intro v
    rw [pose]
    exact (tailMirror v).trans (midMirror v)
  · intro v
    rw [pose]
    exact (tailProtect v).trans (congrArg (texEpochIncomingSlotProtected hp) (congrFun mHeld v))
  · intro v hv
    rw [pose]
    exact (tailOutsideA v hv).trans (congrFun mHeld v)

end TwoTapes.Physical.Preparation
