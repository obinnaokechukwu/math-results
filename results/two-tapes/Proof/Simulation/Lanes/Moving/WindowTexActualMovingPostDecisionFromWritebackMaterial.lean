module
public import WindowTexActualMovingPostWritebackFromWallMaterial
public import WindowTexOriginalActualMovingLastDecisionRoundTrip
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual same reached complete original fixed-lane writeback. -/
def texActualConcreteMovingPostWritebackReachedMaterial {p a b k g r : Nat} (hk:0<k)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r) (D:(Fin (k+1) → Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (base:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (resetPaid:Nat) (A1 D0 W:Int) (trail:Fin k → Int) (L K m n:Nat)
    (reverse:Fin k → Bool) (counts:Fin k → Nat → Nat) :
    Configuration (texOriginalActualAllMovingWritebackCount k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  let post:=texActualR6ConcreteMovingPostBanksMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
  let wallOut:=texActualConcreteMovingPostWallReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid W m
  let c:=phaseSpliceView (⟨0,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩:Fin (texOriginalActualMovingWritebackUniformCount k)) wallOut
  let cost:=fun j:Fin k=>texOriginalActualMovingWritebackLanePaid j.val m K L n A1 D0 W (trail j) (reverse j) (counts j)
  run post.writeback (texActualFixedLanePrefixSeedMaterial c (k-1)) (texActualLaneClockMaterial cost k)

/-- Actual last-slot decision on the same reached writeback image.
The old arithmetic, Bp guide, outer selected cue and original ordinal
are derived from actual reset normalization, real wall clear and
actual measured signed writeback field preservation. -/
theorem texActualMovingPostDecisionFromWritebackMaterial {p a b k g r : Nat} (hk:0<k)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r) (D:(Fin (k+1) → Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (base:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (resetPaid:Nat) (A1 D0 W Bc ALo:Int) (trail:Fin k → Int) (L K m n N u j:Nat)
    (reverse:Fin k → Bool) (counts:Fin k → Nat → Nat)
    (mp:0<m) (np:10≤N) (up:0<u) (uCap:u≤2*m)
    (wallLayout:W=D0+Int.ofNat (4*L)+1)
    (layout:Bc=W+Int.ofNat ((N+2)*m)) (high:ALo+Int.ofNat (u-1)=Bc-2)
    (resetHeld:let G:=texCanonicalActualCountdownLens hk hg b0 hc hb hp hB hd hh hr E
      let mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
      ∀ v,G.oldWord (mid.tapeB v)=G.oldWord (base.tapeB v))
    (wallOff:let mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
      let wallOut:=texActualConcreteMovingPostWallReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid W m
      ∀ v,v≠D0+Int.ofNat (4*L) → wallOut.tapeB v=mid.tapeB v)
    (wallRaw:let mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
      let wallOut:=texActualConcreteMovingPostWallReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid W m
      ∀ v,stationarySlotOld (texEpochRecordGuidePos hg) (wallOut.tapeB v)=stationarySlotOld (texEpochRecordGuidePos hg) (mid.tapeB v))
    (writebackA:(texActualConcreteMovingPostWritebackReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 D0 W trail L K m n reverse counts).headA=A1)
    (writebackB:(texActualConcreteMovingPostWritebackReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 D0 W trail L K m n reverse counts).headB=W+Int.ofNat (6*m))
    (writebackPayload:let wallOut:=texActualConcreteMovingPostWallReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid W m
      let out:=texActualConcreteMovingPostWritebackReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 D0 W trail L K m n reverse counts
      ∀ v,stationarySlotPayload (texEpochRecordGuidePos hg) (out.tapeB v)=stationarySlotPayload (texEpochRecordGuidePos hg) (wallOut.tapeB v))
    (writebackMirror:let wallOut:=texActualConcreteMovingPostWallReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid W m
      let out:=texActualConcreteMovingPostWritebackReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 D0 W trail L K m n reverse counts
      ∀ v,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB v))=
        texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (wallOut.tapeB v)))
    (zero:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-2 → texEpochLaneGuideRead D hg (base.tapeB v) (Fin.castSucc (⟨0,hk⟩:Fin k))=false)
    (rightChart:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-1 →
      decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (base.tapeB v)=1)=decide (v=Bc-1))
    (ruler:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
      ∀ i<u,let w:=base.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (index:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
      texSlotCounterValue u (fun i=>F.digit (base.tapeB (ALo+Int.ofNat i)))=j)
    (ownsA ownsB writesB : Int → Prop) (park:ownsA A1)
    (corridor:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-1 → ownsB v)
    (arith:∀ i<u,ownsB (ALo+Int.ofNat i)) (grant:writesB (W+Int.ofNat (6*m))) :
    let _mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
    let _wallOut:=texActualConcreteMovingPostWallReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid W m
    let out:=texActualConcreteMovingPostWritebackReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 D0 W trail L K m n reverse counts
    let c:=phaseSpliceView (0:Fin 2) out
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
    let lane:Fin k:=⟨0,hk⟩
    let guide:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1)
    let T:=texOriginalActualMovingLastDecisionTable (a:=TexActualSuccessShiftA p a) F D hg lane guide
    let seed:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 c)
    let d:=((Bc-1)-c.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u
    let e:=((Bc-2)-c.headB).toNat+1+1
    let paid:=1+d+e
    let R:=run T seed
    let y:=R paid
    (∀ t<paid,(R t).state≠(15:Fin 20)∧(R t).state≠(19:Fin 20)) ∧
    y.state=(if j+1=2^u then (19:Fin 20) else 15) ∧
    y.headA=A1 ∧ y.headB=c.headB ∧ y.tapeA=c.tapeA ∧ y.tapeB=c.tapeB ∧
    (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧ j<2^u ∧ paid≤(2*N+3)*m := by
  intro mid wallOut out c gr F lane guide T seed d e paid R y
  have cA:c.headA=A1:=writebackA
  have cB:c.headB=W+Int.ofNat (6*m):=writebackB
  have normalized(v:Int):=texActualConcreteCountdownNormalizedObserversMaterial hk hg b0 hc hb hp hB hd hh hr E
    (mid.tapeB v) (base.tapeB v) (resetHeld v)
  have rawSame(v:Int):texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (c.tapeB v))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (base.tapeB v)):=
    (writebackMirror v).trans ((congrArg (texEpochMirrorRawControl hp hd hh hr) (wallRaw v)).trans
      (normalized v).2.2.2.2.2.2.2.2.1)
  have counter(v:Int):=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg b0 hc hb hp hB hd hh hr
    (c.tapeB v) (base.tapeB v) (rawSame v)
  have payloadSame(v:Int)(lo:W+Int.ofNat (6*m)≤v):stationarySlotPayload gr (c.tapeB v)=stationarySlotPayload gr (base.tapeB v):=by
    have nn:(0:Int)≤Int.ofNat (6*m):=Int.ofNat_le.mpr (Nat.zero_le _)
    have ne:v≠D0+Int.ofNat (4*L):=by omega
    exact (writebackPayload v).trans ((congrArg (stationarySlotPayload gr) (wallOff v ne)).trans
      (normalized v).2.2.2.2.2.1)
  have guideSame(v:Int):guide (c.tapeB v)=guide (base.tapeB v):=
    congrArg (fun w:Fin 2=>decide (w=1)) (counter v).2.2.2
  have guideFactor:∀ x y,stationarySlotOld gr x=stationarySlotOld gr y → guide x=guide y:=by
    intro x y held
    unfold guide texRefinedActualFullBpRead
    rw [held]
  have zeroNow(v:Int)(lo:c.headB≤v)(hi:v≤Bc-2):texEpochLaneGuideRead D hg (c.tapeB v) lane.castSucc=false:=by
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    rw [payloadSame v (by rw [←cB]; exact lo)]
    exact zero v (by rw [←cB]; exact lo) hi
  have rightNow(v:Int)(lo:c.headB≤v)(hi:v≤Bc-1):guide (c.tapeB v)=decide (v=Bc-1):=
    (guideSame v).trans (rightChart v (by rw [←cB]; exact lo) hi)
  have rulerNow(i:Nat)(hi:i<u):let w:=c.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u):=
    ⟨((counter _).2.1).trans (ruler i hi).1,((counter _).2.2.1).trans (ruler i hi).2⟩
  have indexNow:texSlotCounterValue u (fun i=>F.digit (c.tapeB (ALo+Int.ofNat i)))=j:=by
    rw [←index]
    apply texSlotCounterValueCongr
    intro i hi
    exact (counter _).1
  exact texOriginalActualMovingLastDecisionRoundTrip F D hg lane guide guideFactor c rfl A1 W Bc ALo m N u j mp np up uCap cA cB layout high
    zeroNow rightNow rulerNow indexNow ownsA ownsB writesB park (fun v lo hi=>corridor v (by rw [←cB]; exact lo) hi) arith
    (by rw [cB]; exact grant)

end TwoTapes.Physical.Preparation
