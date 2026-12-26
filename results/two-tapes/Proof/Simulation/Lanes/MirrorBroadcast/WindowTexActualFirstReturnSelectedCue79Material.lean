module
public import WindowTexActualFirstReturnCue79ActualMeasuredMaterial
public import WindowTexActualFirstReturnCue79ParentLeasesMaterial
public import WindowTexActualFirstReturnParentChartsMaterial
public import WindowTexActualFirstReturnCue79PaidCapMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual concrete selected 79-state literal table, chosen
once from the original packed A/B carrier. Its token/flags, short
ruler, entering mark and record-end are exact physical fields. -/
def texActualFirstReturnSelectedCue79TableMaterial {a b p h k g : Nat}
    (hk : 0<k) (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (hp : 0<p) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃(Fin k→Fin g×Bool)) :
    Table 79 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b) :=
  let gr:=texEpochRecordGuidePos hg
  let bp:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=1)
  let token:=texActualSharedUnitTokenMaterial hr gr
  let first:=fun w=>rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))
  let last:=fun w=>rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))
  let loB:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))
  let hiB:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))
  let lowCap:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
  let lowNav:=fun w=>rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) w)))
  texActualFirstReturnCue79TableMaterial hk G hg hp hd hh hr E
    (texActualFirstReturnShortCapPutMaterial hp hw ha hA) loB hiB lowCap lowNav bp token first last
    (texActualFirstReturnParentRawMarkMaterial hp hd hh hr E) (texActualFirstReturnParentRawEndMaterial hd hh hr)

/-- Actual selected full79 return specialized to the original
parent's concrete dyadic layout. Only the original I1 rectangles
and actual same-run parent/returned-child charts are required.
No prospective local execution, free old short, or new lease. -/
theorem texActualFirstReturnSelectedCue79MeasuredMaterial {a b p h k g K : Nat}
    (hk : 0<k) (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (hp : 0<p) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (c : Configuration 3 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (entry : c.state=0) (s : Nat) (positive : 0<s) (Kroom : 8≤K) (Bp : Int)
    (logical : TexActualVirtualRecordMaterial k g)
    (reached : Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (ownsA ownsB writesA writesB : Int→Prop) :
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let B0:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((k+1)*m-1))
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m)
    let Dp:=Bp+Int.ofNat s
    let gr:=texEpochRecordGuidePos hg
    let bp:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=1)
    let token:=texActualSharedUnitTokenMaterial hr gr
    let first:=fun w=>rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))
    let last:=fun w=>rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))
    let loB:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))
    let hiB:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))
    let lowCap:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let highCap:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let lowNav:=fun w=>rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    c.headB=Bc →
    (∀ i<e,token (c.tapeB (Bc+Int.ofNat i))=true ∧ first (c.tapeB (Bc+Int.ofNat i))=decide (i=0) ∧ last (c.tapeB (Bc+Int.ofNat i))=decide (i+1=e)) →
    (e=0→token (c.tapeB Bc)=false) →
    (∀ i<4*m+1,texActualFirstReturnBEndMaterial hd hh hr gr (c.tapeB (Bc+Int.ofNat e+Int.ofNat i))=(if i+1=4*m+1 then 1 else 0)) →
    (∀ i<K*m,lowNav (c.tapeA (c.headA+Int.ofNat i))=decide (i=0)) →
    (∀ z,Bp≤z → z≤Bc-2→bp (c.tapeB z)=decide (z=Bp)) →
    (∀ i<s,token (c.tapeB (Bp+Int.ofNat i))=true ∧ last (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s)) →
    (∀ i<4*L+1,∀ j,texActualSelectedRecordColumnMaterial hp hd hr hg E (c.tapeB (Dp+Int.ofNat i)) j=
      (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L))) →
    (∀ i≤4*L,texActualFirstReturnBEndMaterial hd hh hr gr (c.tapeB (Dp+Int.ofNat i))=(if i=4*L then 1 else 0)) →
    (∀ i<m,loB (stationarySlotOld gr (reached (B0+Int.ofNat i)))=decide (i=0) ∧ hiB (stationarySlotOld gr (reached (B0+Int.ofNat i)))=decide (i+1=m)) →
    (∀ z,z<Bc-1 → stationarySlotOld gr (c.tapeB z)=stationarySlotOld gr (reached z)) →
    (∀ z,c.headA≤z → z<c.headA+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+15)*L) → ownsB z∧writesB z) →
    let T:=texActualFirstReturnSelectedCue79TableMaterial hk G hg hp h0 hc hb hB hN hw ha hA hd hh hr E
    let seed:=phaseSpliceOldCfg 67 (phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c))
    let n:=2*(2*m)+1
    let Dleft:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)
    let Dhigh:=Dleft+Int.ofNat (2*(2*m))
    let capPaid:=2+m+(m+m+2)
    let stagePaid:=(if e=0 then 1 else e)+n+n
    let destPaid:=((2+((Bc-2-Bp).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(n+n)
    let homePaid:=n+((Dhigh-Bp).toNat+1)+s
    let paid:=capPaid+(1+(stagePaid+(if e=0 then 0 else 1+e)+(destPaid+n+homePaid)))
    let out:=run T seed paid
    TexOriginalMeasuredWriteBank T seed paid out ownsA ownsB ∧ paid≤(k+70)*L ∧
    out.state=(if e=0 then (44:Fin 79) else 78) ∧
    (∀ t<paid,(run T seed t).state≠44 ∧ (run T seed t).state≠78) ∧
    out.headA=c.headA ∧ out.headB=Dp ∧
    (∀ i<n,texActualFirstReturnBDataMaterial hp hd hh hr gr (out.tapeB (Dleft+Int.ofNat i))=
      texActualFirstReturnBDataMaterial hp hd hh hr gr (c.tapeB (Bc+Int.ofNat e+Int.ofNat i))) ∧
    (∀ i<4*L+1,∀ j : Fin k,texEpochLaneGuideRead G hg (out.tapeB (Dp+Int.ofNat i)) j.castSucc=decide (i=2*L)) ∧
    (∀ i<4*L+1,texEpochLaneGuideRead G hg (out.tapeB (Dp+Int.ofNat i)) (Fin.last k)=false) ∧
    texEpochMirrorHighMarker G hg (out.tapeB (Bc-2))=true ∧
    (∀ i<m,lowCap (out.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧ highCap (out.tapeA (c.headA+Int.ofNat i))=decide (i+1=m)) ∧
    (∀ z,texActualFirstReturnBEndMaterial hd hh hr gr (out.tapeB z)=texActualFirstReturnBEndMaterial hd hh hr gr (c.tapeB z) ∧
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (out.tapeB z)).2=(texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (c.tapeB z)).2 ∧
      bp (out.tapeB z)=bp (c.tapeB z)) ∧
    (∀ z,z≠Bc-2 → texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,¬writesB z → out.tapeB z=c.tapeB z) ∧
    (∀ z,z≠Bc-2 → (∀ i<4*L+1,z≠Dp+Int.ofNat i) → out.tapeB z=c.tapeB z) ∧
    (∀ z,texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (out.tapeA z))=
      texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
      texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (out.tapeA z))=
      texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z))) ∧
    (∀ z,stationarySlotPayload (by decide : 0<2) (out.tapeA z)=stationarySlotPayload (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,out.tapeA z≠c.tapeA z → writesA z) := by
  intro L e m B0 Bc Dp gr bp token first last loB hiB lowCap highCap lowNav pose childHeader zeroToken childRecord nav guide header columns ends short rawHeld aRect bRect
    T seed n Dleft Dhigh capPaid stagePaid destPaid homePaid paid out
  obtain ⟨mp,fit,he,hs,bPose,bSpan,stationRoom,slotGrant,approach,shortLease,caller,headerLease,recordLease,leaseA,leaseB,stationLease,tupleGrant,mirrorGrant⟩:=
    texActualFirstReturnCue79ParentLeasesMaterial s k K positive Kroom c.headA Bp ownsA ownsB writesA writesB aRect bRect
  have mp' : 0<m := mp
  have fit' : m≤L := fit
  have nEq : n=4*m+1 := by
    change 2*(2*m)+1=4*m+1
    omega
  have widthEq : 2*(2*m)=4*m := by omega
  have indexBound (i : Nat) (hi : i<n) : i≤4*m := by
    rw [nEq] at hi
    exact Nat.le_of_lt_succ hi
  have shortIndex (i : Nat) (hi : i<m) : i≤4*m :=
    hi.le.trans (by omega)
  have capPose : c.headB=B0+Int.ofNat (m+1) := pose.trans bPose
  obtain ⟨endChart,markChart⟩:=texActualFirstReturnParentStationChartMaterial hp hd hh hr hg E Bp s L c.tapeB logical columns ends
  have shortChart := texActualFirstReturnParentShortChartMaterial hb hp hB hd hr hg B0 Bc m bPose reached c.tapeB short rawHeld
  have limit : n≤K*m := by
    have mul : 8*m≤K*m := Nat.mul_le_mul_right m Kroom
    rw [nEq]
    omega
  have lowChart (i : Nat) (hi : i<n) : lowNav (c.tapeA (c.headA+Int.ofNat i))=decide (i=0) := nav i (hi.trans_le limit)
  have childHeader' (i : Nat) (hi : i<e) : token (c.tapeB (c.headB+Int.ofNat i))=true ∧
      first (c.tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧ last (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=e) := by rw [pose]; exact childHeader i hi
  have left : Bp≤c.headB-2 := by rw [pose]; exact bSpan
  have headerRoom : Dp≤c.headB := by
    rw [pose]
    have hpL : 0<L := Nat.two_pow_pos _
    have room : Dp+Int.ofNat (4*L+1)≤Bc-2 := stationRoom
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at room
    omega
  have radius : 2*m≤2*L := Nat.mul_le_mul_left 2 fit'
  have rightRoom : Dp+Int.ofNat (2*L)+Int.ofNat (2*m)≤c.headB-2 := by
    rw [pose]
    have room : Dp+Int.ofNat (4*L+1)≤Bc-2 := stationRoom
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at room ⊢
    omega
  have rightStation : 2*L+2*m<4*L+1 := by omega
  have np : 0<4*L+1 := by omega
  have centerFit : 2*L<4*L+1 := by omega
  have stationBound : Dp+Int.ofNat (4*L+1)≤c.headB-2 := by rw [pose]; exact stationRoom
  have parkA : ownsA c.headA := by
    have h:=(slotGrant 0 (by omega)).1
    simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using h
  have parkB : ownsB c.headB := by
    rw [pose]
    have span : Bp≤Bc-2 := bSpan
    exact leaseB Bc (by omega) le_rfl
  have localLeaseA (z : Int) (lo : c.headA≤z) (hi : z≤c.headA+Int.ofNat (2*(2*m))) : ownsA z := by
    rw [show 2*(2*m)=4*m by omega] at hi
    exact leaseA z lo hi
  obtain ⟨bank,clock,state,early,homeA,homeB,data,cues,extra,fields,leftHeld,grantB,outside,mirror,capChart,aFields,aOuter,grantA⟩:=
    texActualFirstReturnCue79ActualMeasuredMaterial hk G hg h0 hc hb hp hB ha0 hN hw ha hA hd hh hr E token first last
      (texActualFirstReturnParentRawMarkMaterial hp hd hh hr E) (texActualFirstReturnParentRawEndMaterial hd hh hr) loB hiB
      c entry B0 m mp capPose Bp s e (4*L+1) (2*L) (2*m) positive left headerRoom radius rightRoom np centerFit rightStation stationBound
      childHeader' (fun ez=>by rw [pose]; exact zeroToken ez)
      (fun i hi=>by
        rw [pose,widthEq]
        exact childRecord i (by rw [widthEq] at hi; exact hi)) lowChart
      (fun z lo hi=>guide z lo (by rw [pose] at hi; exact hi)) header endChart markChart ownsA ownsB writesA writesB
      parkA parkB (fun i hi=>slotGrant i (indexBound i hi))
      (fun i hi=>by rw [pose]; exact headerLease i hi)
      (fun i hi=>by rw [pose]; exact recordLease i (indexBound i hi)) localLeaseA
      (fun z lo hi=>leaseB z lo (by rw [pose] at hi; exact hi))
      (fun i hi=>stationLease i (Nat.le_of_lt_succ hi)) (fun i hi=>tupleGrant i (indexBound i hi))
      (fun i hi=>by rw [pose]; exact approach i hi) (fun i hi=>slotGrant i (shortIndex i hi)) shortLease caller shortChart
      (by rw [pose]; exact mirrorGrant)
  -- bind exact computed paid run to the original physical clock.
  -- Native actual79 already proves the clock equality at that same run.
  have clockToPaid : capPaid+(1+(stagePaid+(if e=0 then 0 else 1+e)+((((2+((c.headB-2-Bp).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(n+n))+n+homePaid)))=paid := by
    unfold paid destPaid
    rw [pose]
  have nativeClock := clock.trans clockToPaid
  rw [nativeClock] at bank state early homeA homeB data cues extra fields leftHeld grantB outside mirror capChart aFields aOuter grantA
  have layout : Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat ((k+2)*m) := by
    change Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m)=_
    simp only [Int.ofNat_eq_natCast,Int.natCast_add]
    omega
  have cap : paid≤(k+70)*L := texActualFirstReturnCue79PaidCapMaterial k s e m L mp fit he hs Bp Bc layout
  refine ⟨bank,cap,state,early,homeA,homeB,?_,cues,extra,?_,capChart,fields,?_,grantB,?_,aFields,aOuter,grantA⟩
  · intro i hi
    have h:=data i hi
    rw [pose] at h
    exact h
  · rw [←pose]
    exact mirror
  · intro z away
    exact leftHeld z (by rw [pose]; exact away)
  · intro z away rest
    exact outside z (by rw [pose]; exact away) rest

end TwoTapes.Physical.Preparation
