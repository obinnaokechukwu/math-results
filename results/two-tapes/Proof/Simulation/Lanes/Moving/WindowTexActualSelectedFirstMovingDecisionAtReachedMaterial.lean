module
public import WindowTexOriginalActualMovingLastDecisionRoundTrip
public import WindowTexActualR6ConcreteFirstCounterMovingPreparationBanksMaterial
public import WindowTexActualSelectedFirstCounterWriteProtectedObserversMaterial
public import WindowTexActualEnlargedFirstMovingReadyGrantsMaterial
public import WindowTexActualFirstCueCounterCustodyMaterial
public import WindowTexActualConcreteMovingSuccessCounterFactorsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual first moving classification at attained A2/W-high.
Counter1 is a real output of the corrected ready28, and guide/short
custody is exact on its one actual changed digit. Last 19 iff
b=2 (two slots); otherwise ordinary15. No extra child or execution. -/
theorem texActualSelectedFirstMovingDecisionAtReachedMaterial {q p a b r k g : Nat}
    (hk : 0<k) (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<r) (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (x : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (beforeB : Int→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (s K : Nat) (positive : 0<s) (Kroom : 8≤K) (A1 Bp : Int)
    (ownsA ownsB writesA writesB : Int→Prop) :
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let A2:=A1+Int.ofNat (K*m)
    let H:=W+Int.ofNat (6*m)
    let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    x.headA=A2 → x.headB=H →
    x.tapeB=overwrite beforeB ALo (F.put (beforeB ALo) true) →
    (∀ z,H≤z → z≤Bc-1 → guide (beforeB z)=decide (z=Bc-1)) →
    (∀ l : Fin k,∀ z,H≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (beforeB z) l.castSucc=false) →
    (∀ i<u,let w:=x.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) →
    texSlotCounterValue u (fun i=>F.digit (x.tapeB (ALo+Int.ofNat i)))=1 →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA h0 hc hb hp hB hd hh hr hg D E filler
    let seed:=phaseSpliceView (0:Fin 20) x
    let d:=((Bc-1)-H).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u
    let e:=((Bc-2)-H).toNat+1+1
    let paid:=1+d+e
    let y:=run prep.decision seed paid
    (∀ t<paid,(run prep.decision seed t).state≠(15:Fin 20)∧(run prep.decision seed t).state≠(19:Fin 20)) ∧
    y.state=(if 1+1=2^u then (19:Fin 20) else 15) ∧ y.headA=A2 ∧ y.headB=H ∧
    y.tapeA=x.tapeA ∧ y.tapeB=x.tapeB ∧
    (∀ t≤paid,ownsA (run prep.decision seed t).headA∧ownsB (run prep.decision seed t).headB) ∧ 1<2^u ∧
    paid≤(2*(k+10)+3)*m :=by
  intro L m u Dp W Bc ALo A2 H F guide atA atB changed right zero arith counter aRect bRect prep seed d e paid y
  let c:=phaseSpliceView (0:Fin 2) x
  let lane:Fin k:=⟨0,hk⟩
  have expectedA : c.headA=A2:=atA
  have expectedB : c.headB=H:=atB
  obtain ⟨mp,layout,_,leaseA,_,corridor,grant⟩:=
    texActualEnlargedFirstMovingReadyGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  obtain ⟨up,apart,arithHigh,coords⟩:=texActualEnlargedFirstMovingCounterCoordinatesMaterial s (k+10) positive (by omega) Bp
  have uCap:u≤2*m:=(texLiteralAllocatorWidthTimesSlots s).2
  have factor : ∀ v w,stationarySlotOld (texEpochRecordGuidePos hg) v=stationarySlotOld (texEpochRecordGuidePos hg) w→guide v=guide w:=
    (texActualConcreteMovingSuccessCounterFactorsMaterial h0 hc hb hp hB hd hr hg).2.2.2.2
  have custody:=texActualSelectedFirstCounterWriteTapeCustodyMaterial h0 hc hb hp hB hd hr hg D beforeB x.tapeB ALo changed
  have zeroHere : ∀ z,c.headB≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=false:=by
    intro z lo hi
    rw [expectedB] at lo
    exact ((custody z).2.2.2.2.1 lane.castSucc).trans (zero lane z lo hi)
  have rightHere : ∀ z,c.headB≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1):=by
    intro z lo hi
    rw [expectedB] at lo
    exact (custody z).1.trans (right z lo hi)
  have parked:ownsA A2:=by simpa only [show Int.ofNat (0:Nat)=0 from rfl,Int.add_zero] using (leaseA 0 (Nat.zero_le _)).1
  have startLe:W+Int.ofNat m≤H:=Int.add_le_add_left (Int.ofNat_le.mpr (by omega : m≤6*m)) W
  have lease : ∀ z,c.headB≤z → z≤Bc-1 → ownsB z:=by
    intro z lo hi
    rw [expectedB] at lo
    exact corridor z (startLe.trans lo) hi
  have arithLease : ∀ i<u,ownsB (ALo+Int.ofNat i):=by
    intro i hi
    have upper:ALo+Int.ofNat i<Bc-1:=(coords i hi).1
    have low:H≤ALo+Int.ofNat i:=apart.le.trans (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le i)))
    exact corridor _ (startLe.trans low) upper.le
  have author:writesB c.headB:=by rw [expectedB]; exact grant
  have result:=texOriginalActualMovingLastDecisionRoundTrip F D hg lane guide factor c rfl A2 W Bc ALo m (k+10) u 1
    mp (by omega) up uCap expectedA expectedB layout arithHigh zeroHere rightHere arith counter ownsA ownsB writesB parked lease arithLease author
  have seedEq : phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 c)=seed:=rfl
  have paidEq : 1+(((Bc-1)-c.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u)+(((Bc-2)-c.headB).toNat+1+1)=paid:=by
    rw [expectedB]
  let localTable:=texOriginalActualMovingLastDecisionTable (a:=TexActualSuccessShiftA p a) F D hg lane guide
  have tableEq : localTable=prep.decision:=rfl
  let localSeed:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 c)
  let localPaid:=1+(((Bc-1)-c.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u)+(((Bc-2)-c.headB).toNat+1+1)
  change (∀ t<localPaid,(run localTable localSeed t).state≠(15:Fin 20)∧(run localTable localSeed t).state≠(19:Fin 20)) ∧
    (run localTable localSeed localPaid).state=(if 1+1=2^u then (19:Fin 20) else 15) ∧
    (run localTable localSeed localPaid).headA=A2 ∧ (run localTable localSeed localPaid).headB=c.headB ∧
    (run localTable localSeed localPaid).tapeA=c.tapeA ∧ (run localTable localSeed localPaid).tapeB=c.tapeB ∧
    (∀ t≤localPaid,ownsA (run localTable localSeed t).headA∧ownsB (run localTable localSeed t).headB) ∧
    1<2^u ∧ localPaid≤(2*(k+10)+3)*m at result
  have ls : localSeed=seed:=seedEq
  have lp : localPaid=paid:=paidEq
  rw [tableEq,ls,lp,expectedB] at result
  exact result

end TwoTapes.Physical.Preparation
