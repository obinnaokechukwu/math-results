module
public import WindowTexActualMovingWritebackRawLaneMeasuredMaterial
public import WindowTexActualMovingWritebackLaneBranchMeasuredMaterialFromLowChart
import WindowTexActualMountedTwinBranchEarlyMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualMovingWritebackPaddedLaneMeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingWritebackRawLaneMeasuredMaterialFromLowChart {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry:c.state=0) (A1 D0 W S trail : Int) (L K m slots n : Nat)
    (mp:0<m) (kp:0<K) (stopLive:1+n<slots)
    (atA:c.headA=A1) (atWall:c.headB=W+Int.ofNat (6*m)) (layout:W=D0+Int.ofNat (4*L)+1)
    (signAddress:S=W+Int.ofNat (8*m+1+lane.val))
    (signRead:texEpochLaneGuideRead D hg (c.tapeB S) (Fin.last k)=reverse)
    (firstShort:∀i<m,let w:=c.tapeA (A1+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m))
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
    let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let pair:=signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) lo hi .right .stay true false
  let inlet:=phaseSpliceTable (phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4))
    (texOriginalSignReserveFixedWalk (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) lane.val)
    (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin (lane.val+2))
  let _read:=phaseSpliceTable inlet (texOriginalActualSignReadRows (a:=TexActualSuccessShiftA p a) D hg)
    (phaseSpliceNewMode 8 (Fin.last (lane.val+1))) (0:Fin 3)
  let readSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg (lane.val+2) (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)))
  let readPaid:=m+m+(m+m)+(lane.val+1)+1
  let _pos:=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane false
  let _neg:=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane true
  let C:=texOriginalActualEmittedCount counts n
  let edgeAt:=texWindowTemplateBAddress reverse trail C
  let prePaid:=(S-W).toNat+1+1+(4*L+1)+((trail-D0).toNat+1)+(1+K*m)
  let emitPaid:=n*(K*m+3)+1
  let aPaid:=(A1+Int.ofNat ((1+n)*(K*m))-A1).toNat+1+1+((W-(edgeAt+1)).toNat+1)
  let rPaid:=(6*m+1)+(6*m+1)+((6*m+1)+1+((D0+Int.ofNat (4*L)-edgeAt).toNat+1))+(6*m+1)
  let fPaid:=6*m+1+1+((W-(edgeAt+1)).toNat+1)
  let tailPaid:=1+aPaid+rPaid+(6*m+1+1)+fPaid+(6*m+1)
  let branchPaid:=prePaid+emitPaid+tailPaid
  let paid:=readPaid+branchPaid
  let raw:=texOriginalActualMovingWritebackLaneTable h0 hN hw ha hA hp hd hh hr hg D E lane
  let rawSeed:=phaseSpliceOldCfg 51 (phaseSpliceOldCfg 51 readSeed)
  let Praw:=texOriginalActualMovingWritebackLanePositiveStop lane.val
  let Qraw:=texOriginalActualMovingWritebackLaneNegativeStop lane.val
  let R:=run raw rawSeed
  let y:=R paid
  let word:=fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
  (∀t<paid,(run raw rawSeed t).state≠Praw ∧ (run raw rawSeed t).state≠Qraw) ∧
  (y.state=if reverse then Qraw else Praw) ∧
  (∀t≤paid,ownsA (run raw rawSeed t).headA∧ownsB (run raw rawSeed t).headB) ∧ y.headA=A1 ∧ y.headB=W+Int.ofNat (6*m) ∧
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
  intro lo hi pair inlet read readSeed readPaid pos neg C edgeAt prePaid emitPaid aPaid rPaid fPaid tailPaid branchPaid paid raw rawSeed Praw Qraw R y word
  have Sbound:W+Int.ofNat (6*m)≤S:=by
    rw [signAddress]
    change W+((6*m:Nat):Int)≤W+((8*m+1+lane.val:Nat):Int)
    omega
  have bLease(i:Nat)(bi:i≤2*m+lane.val+1):ownsB (c.headB+Int.ofNat i):=by
    rw [atWall]
    apply leaseB
    · rw [layout]
      change D0≤D0+((4*L:Nat):Int)+1+((6*m:Nat):Int)+(i:Int)
      omega
    · rw [signAddress]
      change W+((6*m:Nat):Int)+(i:Int)≤W+((8*m+1+lane.val:Nat):Int)
      omega
  have aLease(i:Nat)(bi:i<m):ownsA (c.headA+Int.ofNat i):=by
    rw [atA]
    apply homeLease
    · change A1≤A1+(i:Int)
      omega
    · apply Or.inr
      change A1+(i:Int)≤A1+((6*m:Nat):Int)
      omega
  obtain ⟨readEarly,readExact,readVisit⟩:=
    texActualMovingSignReadFromWHighMaterial D hg lo hi c entry W m lane.val mp atWall
      (by rw [atA]; exact firstShort) ownsA ownsB aLease bLease
  let u:=run read readSeed readPaid
  let posId:=phaseSpliceNewMode (8+(lane.val+2)) (1:Fin 3)
  let negId:=phaseSpliceNewMode (8+(lane.val+2)) (2:Fin 3)
  have mode:u.state=if reverse then negId else posId:=by
    change (run read readSeed readPaid).state=_
    rw [readExact]
    change phaseSpliceNewMode (8+(lane.val+2)) (if texEpochLaneGuideRead D hg
      (c.tapeB (W+Int.ofNat (8*m+1+lane.val))) (Fin.last k) then (2:Fin 3) else 1)=_
    rw [←signAddress,signRead]
    cases reverse <;> rfl
  let x:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b):=⟨0,c.tapeA,c.tapeB,A1,S⟩
  let branchSeed:Configuration 51 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b):=⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
  have hx:phaseSpliceView (0:Fin 51) u=branchSeed:=by
    have eta (v:Configuration 51 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)):
        v=⟨v.state,v.tapeA,v.tapeB,v.headA,v.headB⟩:=by cases v; rfl
    rw [eta (phaseSpliceView (0:Fin 51) u)]
    change (⟨0,(run read readSeed readPaid).tapeA,(run read readSeed readPaid).tapeB,
      (run read readSeed readPaid).headA,(run read readSeed readPaid).headB⟩:Configuration 51 _ _)=_
    rw [readExact,atA,←signAddress]
  have aChart:TexActualMovingPostParentLowChartMaterial A1 slots K m
    (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))) x:=chart
  obtain ⟨measured,bMode,bA,bB,bEmit,bRemain,bOther,bOutside,bGuide,bRaw,bProtect,bOutsideA⟩:=
    texActualMovingWritebackLaneBranchMeasuredMaterialFromLowChart h0 hN hw ha hA hp hd hh hr hg D E lane reverse x rfl
      A1 D0 W S trail L K m slots n mp kp stopLive rfl rfl layout Sbound counts countLe
      aChart flags short valid cap home wLeft sLeft wWall clear trailChart inside
      ownsA ownsB writesA writesB leaseA homeLease stageGrant leaseB grant
  let chosen:=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane reverse
  let branchOut:=run chosen branchSeed branchPaid
  have chosenRun:TexOriginalMeasuredWriteBank chosen branchSeed branchPaid branchOut ownsA ownsB:=measured
  have chosenMode:branchOut.state=(50:Fin 51):=bMode
  have selected(sign:Bool)(eq:reverse=sign):chosen=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane sign:=
    congrArg (fun rad=>texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane rad) eq
  have diff:posId≠negId:=by
    intro eq
    have v:=congrArg Fin.val eq
    dsimp [posId,negId,phaseSpliceNewMode] at v
    omega
  have positive:0<branchPaid:=by dsimp [branchPaid,tailPaid]; omega
  have pVisits:reverse=false → ∀t≤branchPaid,ownsA (run pos (phaseSpliceView (0:Fin 51) u) t).headA∧ownsB (run pos (phaseSpliceView (0:Fin 51) u) t).headB:=by
    intro sign t ht
    have tab:chosen=pos:=selected false sign
    rw [hx,←tab]
    exact chosenRun.visits t ht
  have nVisits:reverse=true → ∀t≤branchPaid,ownsA (run neg (phaseSpliceView (0:Fin 51) u) t).headA∧ownsB (run neg (phaseSpliceView (0:Fin 51) u) t).headB:=by
    intro sign t ht
    have tab:chosen=neg:=selected true sign
    rw [hx,←tab]
    exact chosenRun.visits t ht
  obtain ⟨lift,pre,allVisits⟩:=texOriginalActualSignBranchMount read pos neg posId negId diff
    (0:Fin 51) (0:Fin 51) readSeed readPaid u rfl readEarly reverse mode branchPaid positive ownsA ownsB readVisit pVisits nVisits
  have pEarly:reverse=false → ∀i<branchPaid,(run pos (phaseSpliceView (0:Fin 51) u) i).state≠(50:Fin 51):=by
    intro sign i hi
    have tab:chosen=pos:=selected false sign
    rw [hx,←tab,←chosenMode]
    exact chosenRun.first i hi
  have nEarly:reverse=true → ∀i<branchPaid,(run neg (phaseSpliceView (0:Fin 51) u) i).state≠(50:Fin 51):=by
    intro sign i hi
    have tab:chosen=neg:=selected true sign
    rw [hx,←tab,←chosenMode]
    exact chosenRun.first i hi
  have noEarly:∀t<paid,(R t).state≠Praw∧(R t).state≠Qraw:=
    texActualMountedTwinBranchEarlyMaterial R (run read readSeed)
      (run pos (phaseSpliceView (0:Fin 51) u)) (run neg (phaseSpliceView (0:Fin 51) u))
      (50:Fin 51) reverse readPaid branchPaid pre lift pEarly nEarly
  have endpoint:R paid=if reverse then
    phaseSpliceNewCfg (8+(lane.val+2)+3+51) (run neg (phaseSpliceView (0:Fin 51) u) branchPaid)
    else phaseSpliceOldCfg 51 (phaseSpliceNewCfg (8+(lane.val+2)+3) (run pos (phaseSpliceView (0:Fin 51) u) branchPaid)):=
    lift branchPaid le_rfl positive
  rw [hx] at endpoint
  refine ⟨noEarly,?_⟩
  cases reverse
  · rw [ite_eq_right Bool.false_ne_true] at endpoint
    rw [show y=R paid from rfl,endpoint]
    exact ⟨congrArg (fun q=>phaseSpliceOldMode 51 (phaseSpliceNewMode (8+(lane.val+2)+3) q)) bMode,
      allVisits,bA,bB,bEmit,bRemain,bOther,bOutside,bGuide,bRaw,bProtect,bOutsideA⟩
  · rw [ite_eq_left rfl] at endpoint
    rw [show y=R paid from rfl,endpoint]
    exact ⟨congrArg (phaseSpliceNewMode (8+(lane.val+2)+3+51)) bMode,
      allVisits,bA,bB,bEmit,bRemain,bOther,bOutside,bGuide,bRaw,bProtect,bOutsideA⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingWritebackPaddedLaneMeasuredMaterialFromLowChart {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry:c.state=0) (A1 D0 W S trail : Int) (L K m slots n : Nat)
    (mp:0<m) (kp:0<K) (stopLive:1+n<slots)
    (atA:c.headA=A1) (atWall:c.headB=W+Int.ofNat (6*m)) (layout:W=D0+Int.ofNat (4*L)+1)
    (signAddress:S=W+Int.ofNat (8*m+1+lane.val))
    (signRead:texEpochLaneGuideRead D hg (c.tapeB S) (Fin.last k)=reverse)
    (firstShort:∀i<m,let w:=c.tapeA (A1+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m))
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
    let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let pair:=signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) lo hi .right .stay true false
  let inlet:=phaseSpliceTable (phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4))
    (texOriginalSignReserveFixedWalk (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) lane.val)
    (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin (lane.val+2))
  let _read:=phaseSpliceTable inlet (texOriginalActualSignReadRows (a:=TexActualSuccessShiftA p a) D hg)
    (phaseSpliceNewMode 8 (Fin.last (lane.val+1))) (0:Fin 3)
  let readSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg (lane.val+2) (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)))
  let readPaid:=m+m+(m+m)+(lane.val+1)+1
  let _pos:=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane false
  let _neg:=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane true
  let C:=texOriginalActualEmittedCount counts n
  let edgeAt:=texWindowTemplateBAddress reverse trail C
  let prePaid:=(S-W).toNat+1+1+(4*L+1)+((trail-D0).toNat+1)+(1+K*m)
  let emitPaid:=n*(K*m+3)+1
  let aPaid:=(A1+Int.ofNat ((1+n)*(K*m))-A1).toNat+1+1+((W-(edgeAt+1)).toNat+1)
  let rPaid:=(6*m+1)+(6*m+1)+((6*m+1)+1+((D0+Int.ofNat (4*L)-edgeAt).toNat+1))+(6*m+1)
  let fPaid:=6*m+1+1+((W-(edgeAt+1)).toNat+1)
  let tailPaid:=1+aPaid+rPaid+(6*m+1+1)+fPaid+(6*m+1)
  let branchPaid:=prePaid+emitPaid+tailPaid
  let paid:=readPaid+branchPaid
  let _raw:=texOriginalActualMovingWritebackLaneTable h0 hN hw ha hA hp hd hh hr hg D E lane
  let _rawSeed:=phaseSpliceOldCfg 51 (phaseSpliceOldCfg 51 readSeed)
  let _Praw:=texOriginalActualMovingWritebackLanePositiveStop lane.val
  let _Qraw:=texOriginalActualMovingWritebackLaneNegativeStop lane.val
  let _bound:=texOriginalActualMovingWritebackLaneFits lane
  let T:=texOriginalActualMovingWritebackPaddedLane h0 hN hw ha hA hp hd hh hr hg D E lane
  let seed:Configuration (texOriginalActualMovingWritebackUniformCount k) _ _:=⟨⟨0,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩,c.tapeA,c.tapeB,c.headA,c.headB⟩
  let P:Fin (texOriginalActualMovingWritebackUniformCount k):=⟨texOriginalActualMovingWritebackUniformCount k-2,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩
  let Q:Fin (texOriginalActualMovingWritebackUniformCount k):=⟨texOriginalActualMovingWritebackUniformCount k-1,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩
  let y:=run T seed paid
  let word:=fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
  (∀t<paid,(run T seed t).state≠P ∧ (run T seed t).state≠Q) ∧
  (y.state=if reverse then Q else P) ∧
  (∀t≤paid,ownsA (run T seed t).headA∧ownsB (run T seed t).headB) ∧ y.headA=A1 ∧ y.headB=W+Int.ofNat (6*m) ∧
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
  intro lo hi pair inlet read readSeed readPaid pos neg C edgeAt prePaid emitPaid aPaid rPaid fPaid tailPaid branchPaid paid raw rawSeed Praw Qraw bound T seed P Q y word
  obtain ⟨rawEarly,rawMode,rawVisits,rawA,rawB,rawEmit,rawRemain,rawOther,rawOutside,rawGuide,rawMirror,rawProtect,rawOutsideA⟩:=
    texActualMovingWritebackRawLaneMeasuredMaterialFromLowChart h0 hN hw ha hA hp hd hh hr hg D E lane reverse c entry A1 D0 W S trail L K m slots n
      mp kp stopLive atA atWall layout signAddress signRead firstShort counts countLe chart flags short valid cap home wLeft sLeft wWall clear trailChart inside
      ownsA ownsB writesA writesB leaseA homeLease stageGrant leaseB grant
  have different:Praw≠Qraw:=texActualMovingWritebackStopsDistinctMaterial lane.val
  have hit: (run raw rawSeed paid).state=Praw∨(run raw rawSeed paid).state=Qraw:=by
    cases reverse
    · exact Or.inl rawMode
    · exact Or.inr rawMode
  obtain ⟨replay,early,_,vis⟩:=texOriginalPadTwoMeasured bound Praw Qraw different raw rawSeed paid rawEarly hit ownsA ownsB rawVisits
  let embed:=fun v:Configuration (texOriginalActualMovingWritebackLaneCount lane.val) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>
    (⟨texOriginalPadTwoMode bound Praw Qraw v.state,v.tapeA,v.tapeB,v.headA,v.headB⟩:Configuration (texOriginalActualMovingWritebackUniformCount k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
  let rawZero:Fin (texOriginalActualMovingWritebackLaneCount lane.val):=⟨0,by unfold texOriginalActualMovingWritebackLaneCount; omega⟩
  have p0:rawZero≠Praw:=by
    intro eq
    have v:=congrArg Fin.val eq
    dsimp [rawZero,Praw,texOriginalActualMovingWritebackLanePositiveStop,phaseSpliceOldMode,phaseSpliceNewMode] at v
    omega
  have n0:rawZero≠Qraw:=by
    intro eq
    have v:=congrArg Fin.val eq
    dsimp [rawZero,Qraw,texOriginalActualMovingWritebackLaneNegativeStop,phaseSpliceNewMode] at v
    omega
  have rawMode0:rawSeed.state=rawZero:=by
    apply Fin.ext
    change c.state.val=0
    exact congrArg Fin.val entry
  have same:embed rawSeed=seed:=by
    change (⟨texOriginalPadTwoMode bound Praw Qraw rawSeed.state,c.tapeA,c.tapeB,c.headA,c.headB⟩:
      Configuration (texOriginalActualMovingWritebackUniformCount k) _ _)=_
    rw [rawMode0]
    rw [show texOriginalPadTwoMode bound Praw Qraw rawZero=(⟨0,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩:Fin (texOriginalActualMovingWritebackUniformCount k)) by
      unfold texOriginalPadTwoMode
      rw [ite_eq_right p0,ite_eq_right n0]]
  change ∀ t≤paid,run T (embed rawSeed) t=embed (run raw rawSeed t) at replay
  change ∀ t<paid,(run T (embed rawSeed) t).state≠P∧(run T (embed rawSeed) t).state≠Q at early
  change ∀ t≤paid,ownsA (run T (embed rawSeed) t).headA∧ownsB (run T (embed rawSeed) t).headB at vis
  rw [same] at replay early vis
  have pose:y=embed (run raw rawSeed paid):=replay paid le_rfl
  refine ⟨early,?_,vis,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]
    change texOriginalPadTwoMode bound Praw Qraw (run raw rawSeed paid).state=_
    rw [rawMode]
    cases reverse
    · change texOriginalPadTwoMode bound Praw Qraw Praw=P
      unfold texOriginalPadTwoMode
      rw [ite_eq_left rfl]
    · change texOriginalPadTwoMode bound Praw Qraw Qraw=Q
      unfold texOriginalPadTwoMode
      rw [ite_eq_right (Ne.symm different),ite_eq_left rfl]
  · rw [pose]; exact rawA
  · rw [pose]; exact rawB
  · intro i hi t ht; rw [pose]; exact rawEmit i hi t ht
  · intro i hi; rw [pose]; exact rawRemain i hi
  · intro j hj z; rw [pose]; exact rawOther j hj z
  · intro z hz; rw [pose]; exact rawOutside z hz
  · intro z; rw [pose]; exact rawGuide z
  · intro z; rw [pose]; exact rawMirror z
  · intro z; rw [pose]; exact rawProtect z
  · intro z hz; rw [pose]; exact rawOutsideA z hz

end TwoTapes.Physical.Preparation
