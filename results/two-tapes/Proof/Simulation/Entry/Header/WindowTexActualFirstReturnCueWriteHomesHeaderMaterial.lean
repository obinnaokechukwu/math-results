module
public import WindowTexActualFirstReturnCueDestinationWriteMaterial
public import WindowTexActualFirstReturnHomesHeaderMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Distinct true 24-state cue-bearing return tail reaches actual
A1,Dp after verified parent writeback and real header exit. -/
def texActualFirstReturnCueWriteHomesHeaderTableMaterial {a b p h k g : Nat}
    (hk : 0<k) (D : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (bp token last : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Bool)
    (mark : Fin (TexOriginalSharedFrameB p b)→Fin k→Bool) (recordEnd : Fin (TexOriginalSharedFrameB p b)→Bool)
    (low : Fin (2*TexSelectedAllocatorFullA p a)→Bool) :=
  phaseSpliceTable
    (texActualFirstReturnCueDestinationWriteTableMaterial (a:=a) hk D hg hp hd hh hr E bp token last mark recordEnd low)
    (texActualFirstReturnHomesHeaderBankMaterial low bp token last)
    (phaseSpliceNewMode ((((3+2)+2)+4)+(3+2)) (1:Fin 2))
    (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2)))

theorem texActualFirstReturnCueWriteHomesHeaderMeasuredMaterial {a b p h k g : Nat}
    (hk : 0<k) (D : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (token last : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b))→Bool)
    (mark : Fin (TexOriginalSharedFrameB p (TexFixedArithRaw b))→Fin k→Bool)
    (recordEnd : Fin (TexOriginalSharedFrameB p (TexFixedArithRaw b))→Bool)
    (low : Fin (2*TexSelectedAllocatorFullA p a)→Bool)
    (c : Configuration 3 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (entry : c.state=0)
    (Bp : Int) (s stationN center d : Nat) (positive : 0<s) (np : 0<stationN) (centerFit : center<stationN)
    (left : Bp≤c.headB-2) (headerRoom : Bp+Int.ofNat s≤c.headB) (radius : d≤center)
    (rightRoom : Bp+Int.ofNat s+Int.ofNat center+Int.ofNat d≤c.headB-2) (rightStation : center+d<stationN) :
    let gr:=texEpochRecordGuidePos hg
    let bp:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=1)
    let projectA:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp (stationarySlotOld (by decide : 0<2) w)
    let n:=2*d+1
    let Dleft:=Bp+Int.ofNat s+Int.ofNat center-Int.ofNat d
    let Dhigh:=Dleft+Int.ofNat (2*d)
    (∀ z,Bp≤z→z≤c.headB-2→bp (c.tapeB z)=decide (z=Bp)) →
    (∀ i<s,token (c.tapeB (Bp+Int.ofNat i))=true ∧ last (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s)) →
    (∀ i<stationN,recordEnd (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat s+Int.ofNat i)))=decide (i+1=stationN)) →
    (∀ i<stationN,∀ j,mark (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j=decide (i=center)) →
    (∀ i<n,stationaryTaggedSlotLast (projectA (c.tapeA (c.headA+Int.ofNat i)))=(if i+1=n then 1 else 0)) →
    (∀ i<n,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0)) →
    ∀ (ownsA ownsB writesB : Int→Prop),
    (∀ z,c.headA≤z→z≤c.headA+Int.ofNat (2*d) → ownsA z) →
    (∀ z,Bp≤z→z≤c.headB → ownsB z) →
    (∀ i<stationN,ownsB (Bp+Int.ofNat s+Int.ofNat i) ∧ writesB (Bp+Int.ofNat s+Int.ofNat i)) →
    (∀ i<n,writesB (Dleft+Int.ofNat i)) →
    let T:=texActualFirstReturnCueWriteHomesHeaderTableMaterial (a:=a) hk D hg hp hd hh hr E bp token last mark recordEnd low
    let start:=phaseSpliceOldCfg ((2+2)+2) (phaseSpliceOldCfg 2
      (phaseSpliceOldCfg (3+2) (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))))
    let destPaid:=((2+((c.headB-2-Bp).toNat+1)+s)+(stationN+(stationN-center)))+(n+n)
    let homePaid:=n+((Dhigh-Bp).toNat+1)+s
    let paid:=destPaid+n+homePaid
    let out:=run T start paid
    TexOriginalMeasuredWriteBank T start paid out ownsA ownsB ∧
    out.state=phaseSpliceNewMode (((((3+2)+2)+4)+(3+2))+2) (phaseSpliceNewMode (2+2) (1:Fin 2)) ∧
    out.headA=c.headA ∧ out.headB=Bp+Int.ofNat s ∧ out.tapeA=c.tapeA ∧
    (∀ i<n,texActualFirstReturnBDataMaterial hp hd hh hr gr (out.tapeB (Dleft+Int.ofNat i))=
      stationaryTaggedSlotData hp (projectA (c.tapeA (c.headA+Int.ofNat i)))) ∧
    (∀ i<stationN,∀ j : Fin k,texEpochLaneGuideRead D hg (out.tapeB (Bp+Int.ofNat s+Int.ofNat i)) j.castSucc=decide (i=center)) ∧
    (∀ i<stationN,texEpochLaneGuideRead D hg (out.tapeB (Bp+Int.ofNat s+Int.ofNat i)) (Fin.last k)=false) ∧
    (∀ z,texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      texActualFirstReturnBEndMaterial hd hh hr gr (out.tapeB z)=texActualFirstReturnBEndMaterial hd hh hr gr (c.tapeB z) ∧
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (out.tapeB z)).2=
        (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (c.tapeB z)).2 ∧
      bp (out.tapeB z)=bp (c.tapeB z)) ∧
    (∀ z,¬writesB z → out.tapeB z=c.tapeB z) := by
  intro gr bp projectA n Dleft Dhigh guide header endChart markChart edgeChart lowChart ownsA ownsB writesB leaseA leaseB stationLease grant
    T start destPaid homePaid paid out
  let A:=2*TexSelectedAllocatorFullA p a
  let B:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)
  let pre:=texActualFirstReturnCueDestinationWriteTableMaterial (a:=a) hk D hg hp hd hh hr E bp token last mark recordEnd low
  let preSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg (3+2) (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))))
  let preOut:=run pre preSeed (destPaid+n)
  let region:=fun z : Int=>∃ i<stationN,z=Bp+Int.ofNat s+Int.ofNat i
  let localWrites:=fun z=>writesB z ∧ region z
  have stationGrant (i : Nat) (hi : i<stationN) :
      ownsB (Bp+Int.ofNat s+Int.ofNat i) ∧ localWrites (Bp+Int.ofNat s+Int.ofNat i) :=
    ⟨(stationLease i hi).1,⟨(stationLease i hi).2,⟨i,hi,rfl⟩⟩⟩
  have tupleGrant (i : Nat) (hi : i<n) : localWrites (Dleft+Int.ofNat i) := by
    let j:=center-d+i
    have within : j<stationN := by
      dsimp [n] at hi
      dsimp [j]
      omega
    have eq : Dleft+Int.ofNat i=Bp+Int.ofNat s+Int.ofNat j := by
      change Bp+Int.ofNat s+Int.ofNat center-Int.ofNat d+Int.ofNat i=
        Bp+Int.ofNat s+Int.ofNat (center-d+i)
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_sub radius]
      omega
    exact ⟨grant i hi,⟨j,within,eq⟩⟩
  obtain ⟨preRun,preState,preA,preB,preTapeA,preData,preCues,preExtra,preFields,preGrant⟩:=
    texActualFirstReturnCueDestinationWriteMeasuredMaterial hk D hg h0 hc hb hp hB hd hh hr E token last mark recordEnd low c entry
      Bp s stationN center d positive np centerFit left headerRoom radius rightRoom guide header endChart markChart edgeChart lowChart
      ownsA ownsB localWrites leaseA leaseB stationGrant tupleGrant
  let homeSeed : Configuration 2 A B:=⟨0,preOut.tapeA,preOut.tapeB,preOut.headA,preOut.headB⟩
  have unchangedHeader (i : Nat) (hi : i<s) : preOut.tapeB (Bp+Int.ofNat i)=c.tapeB (Bp+Int.ofNat i) := by
    apply preGrant
    intro allowed
    obtain ⟨j,hj,eq⟩:=allowed.2
    simp only [Int.ofNat_eq_natCast] at eq
    omega
  have actualHeader (i : Nat) (hi : i<s) : token (homeSeed.tapeB (Bp+Int.ofNat i))=true ∧ last (homeSeed.tapeB (Bp+Int.ofNat i))=decide (i+1=s) := by
    change token (preOut.tapeB (Bp+Int.ofNat i))=_ ∧ last (preOut.tapeB (Bp+Int.ofNat i))=_
    rw [unchangedHeader i hi]
    exact header i hi
  obtain ⟨_aOwn,_recordOwn,_writeOwn,leftBound,highBound⟩:=
    texActualFirstReturnParentDestinationLeaseMaterial c.headA Bp c.headB s center d radius rightRoom ownsA ownsB writesB leaseA leaseB grant
  have actualLow (z : Int) (lo : c.headA≤z) (hi : z≤c.headA+Int.ofNat (2*d)) :
      low (homeSeed.tapeA z)=decide (z=c.headA) := by
    let i:=(z-c.headA).toNat
    have cast : Int.ofNat i=z-c.headA := Int.toNat_of_nonneg (by omega)
    have coord : c.headA+Int.ofNat i=z := by omega
    have lim : i<n := by
      have h : Int.ofNat i≤Int.ofNat (2*d) := by rw [cast]; omega
      exact Nat.lt_succ_of_le (Int.ofNat_le.mp h)
    have raw:=lowChart i lim
    rw [coord] at raw
    have eq : (i=0)↔z=c.headA := by
      constructor
      · intro h
        rw [h] at coord
        change c.headA+0=z at coord
        omega
      · intro h
        dsimp [i]
        rw [h]
        simp
    change low (preOut.tapeA z)=_
    rw [show preOut.tapeA=c.tapeA from preTapeA]
    exact raw.trans (decide_eq_decide.mpr eq)
  have actualBp (z : Int) (lo : Bp≤z) (hi : z≤Dhigh) : bp (homeSeed.tapeB z)=decide (z=Bp) := by
    change bp (preOut.tapeB z)=_
    have held : bp (preOut.tapeB z)=bp (c.tapeB z) := (preFields z).2.2.2
    rw [held,guide z lo (hi.trans highBound)]
  have aRange : c.headA≤homeSeed.headA ∧ homeSeed.headA≤c.headA+Int.ofNat (2*d) := by
    change c.headA≤preOut.headA ∧ preOut.headA≤c.headA+Int.ofNat (2*d)
    rw [show preOut.headA=c.headA+Int.ofNat (2*d) from preA]
    simp only [Int.ofNat_eq_natCast]
    omega
  have highLeft : Bp≤Dhigh := by
    have nn : (0:Int)≤Int.ofNat (2*d) := Int.ofNat_le.mpr (Nat.zero_le _)
    have grow:=Int.add_le_add_left nn Dleft
    rw [Int.add_zero] at grow
    exact leftBound.trans grow
  have bRange : Bp≤homeSeed.headB ∧ homeSeed.headB≤Dhigh := by
    change Bp≤preOut.headB ∧ preOut.headB≤Dhigh
    rw [show preOut.headB=Dhigh from preB]
    exact ⟨highLeft,le_rfl⟩
  have headerLease (i : Nat) (hi : i≤s) : ownsB (Bp+Int.ofNat i) := by
    apply leaseB
    · simp only [Int.ofNat_eq_natCast]; omega
    · exact (Int.add_le_add_left (Int.ofNat_le.mpr hi) Bp).trans headerRoom
  have home:=texActualFirstReturnHomesHeaderMeasuredMaterial low bp token last homeSeed rfl c.headA Bp
    (c.headA+Int.ofNat (2*d)) Dhigh aRange bRange actualLow actualBp s positive actualHeader ownsA ownsB leaseA
    (fun z lo hi=>leaseB z lo (by omega)) headerLease
  let homeBank:=texActualFirstReturnHomesHeaderBankMaterial low bp token last
  have aTime : (homeSeed.headA-c.headA).toNat+1=n := by
    change (preOut.headA-c.headA).toNat+1=n
    rw [show preOut.headA=c.headA+Int.ofNat (2*d) from preA]
    have eq : c.headA+Int.ofNat (2*d)-c.headA=Int.ofNat (2*d) := by omega
    rw [eq,show (Int.ofNat (2*d)).toNat=2*d from Int.toNat_natCast _]
  have bTime : (homeSeed.headB-Bp).toNat+1=(Dhigh-Bp).toNat+1 := by
    change (preOut.headB-Bp).toNat+1=_
    rw [show preOut.headB=Dhigh from preB]
  let fin : Configuration ((2+2)+2) A B:=⟨phaseSpliceNewMode (2+2) 1,preOut.tapeA,preOut.tapeB,c.headA,Bp+Int.ofNat s⟩
  have homeMeasured : ReadOnlyBankRun homeBank (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 homeSeed))
      homePaid (phaseSpliceNewMode (2+2) 1) c.headA (Bp+Int.ofNat s) ownsA ownsB := by
    have clock : (((homeSeed.headA-c.headA).toNat+1)+((homeSeed.headB-Bp).toNat+1))+s=homePaid := by
      change _=n+((Dhigh-Bp).toNat+1)+s
      rw [aTime,bTime]
    rw [←clock]
    exact home
  have hBank : TexOriginalMeasuredWriteBank homeBank (phaseSpliceView (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2))) preOut)
      homePaid fin ownsA ownsB := ⟨homeMeasured.1,homeMeasured.2.1,homeMeasured.2.2⟩
  have packed : TexOriginalMeasuredWriteBank pre preSeed (destPaid+n) preOut ownsA ownsB := preRun
  have homePos : 0<homePaid := by
    change 0<(n+((Dhigh-Bp).toNat+1))+s
    exact positive.trans_le (Nat.le_add_left _ _)
  have joined:=@texOriginalMeasuredWriteBankAppend 18 6 A B pre homeBank preSeed preOut
    (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2))) fin (destPaid+n) homePaid homePos ownsA ownsB packed hBank
  have joint : TexOriginalMeasuredWriteBank T start paid (phaseSpliceNewCfg 18 fin) ownsA ownsB := by
    have state : preOut.state=phaseSpliceNewMode 16 (1:Fin 2) := preState
    rw [state] at joined
    have tableEq : T=phaseSpliceTable pre homeBank (phaseSpliceNewMode 16 (1:Fin 2)) (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2))) := rfl
    have seedEq : start=phaseSpliceOldCfg 6 preSeed := rfl
    have clockEq : paid=destPaid+n+homePaid := rfl
    rw [tableEq,seedEq,clockEq]
    exact joined
  have endpoint : out=phaseSpliceNewCfg 18 fin := joint.atStop
  refine ⟨endpoint.symm ▸ joint,congrArg Configuration.state endpoint,congrArg Configuration.headA endpoint,congrArg Configuration.headB endpoint,?_,?_,?_,?_,?_,?_⟩
  · rw [endpoint]
    exact preTapeA
  · intro i hi
    rw [endpoint]
    exact preData i hi
  · intro i hi j
    rw [endpoint]
    exact preCues i hi j
  · intro i hi
    rw [endpoint]
    exact preExtra i hi
  · intro z
    rw [endpoint]
    exact preFields z
  · intro z no
    rw [endpoint]
    exact preGrant z (fun h=>no h.1)

end TwoTapes.Physical.Preparation
