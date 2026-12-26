module
public import WindowTexOriginalActualSuccessfulShiftLaneTable
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact early measured shift prefix, clear→emit→cue→active
stage inlet. The saved validity is used on actual A fields
and the temporary cue is earned from the reached W+a, not
from an independently proposed pose. -/
theorem texOriginalActualSuccessfulShiftPrefix {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (rightFactor : ∀ x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y→parentRight x=parentRight y)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (Aj W Bc : Int) (m used n : Nat) (mp : 0<m) (fit : used≤m) (np : 0<n)
    (atA : c.headA=Aj) (atB : c.headB=W+Int.ofNat (6*m)) (layout : Bc=W+Int.ofNat ((n+2)*m))
    (left : ∀ i≤6*m,texEpochRecordLeftRead hg (c.tapeB (W+Int.ofNat i))=decide (i=0))
    (prefixChart : ∀ i<m,let w:=c.tapeA (Aj+Int.ofNat i); (texEpochIncomingSlotDatum hp E w lane).2=decide (i<used) ∧ shortHigh w=decide (i+1=m))
    (zeroOutside : ∀ z,W+Int.ofNat (6*m)<z→z≤Bc-2 →texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=false)
    (rightChart : ∀ z,W≤z→z≤Bc-1 →parentRight (c.tapeB z)=decide (z=Bc-1))
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (Aj+Int.ofNat i) ∧ writesA (Aj+Int.ofNat i))
    (nearA : ownsA (Aj+Int.ofNat m))
    (leaseB : ∀ z,W≤z→z≤Bc-1∨z≤W+Int.ofNat (6*m)→ ownsB z)
    (grantB : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let clear:=texEpochClearSelectedStationaryGuideTable (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) D hg lane
    let emit:=texOriginalActualWindowShiftEmitRows hp hd hh hr hg E lane shortHigh
    let cue:=texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane true
    let seek:=texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) parentRight
    let back:=texActualSuccessShiftLeaveBLeft (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let cross:=texActualSuccessShiftLeaveARight (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let inlet:=phaseSpliceTable (phaseSpliceTable seek back (1:Fin 2) (0:Fin 2)) cross (3:Fin 4) (0:Fin 2)
    let a4:=phaseSpliceTable clear emit (1:Fin 2) (0:Fin 2)
    let a6:=phaseSpliceTable a4 cue (3:Fin 4) (0:Fin 2)
    let T:=phaseSpliceTable a6 inlet (5:Fin 6) (0:Fin 6)
    let seed:=phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    let d:=((Bc-1)-(W+Int.ofNat used)).toNat+1
    let paid:=(6*m+1)+m+1+(d+1+1)
    let R:=run T seed
    let y:=R paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=11 ∧
    y.headA=Aj+Int.ofNat m ∧ y.headB=Bc-2 ∧
    (∀ i<used,texEpochIncomingSlotDatum hp E (y.tapeA (Aj+Int.ofNat i)) lane=
      ((texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) lane).1,true)) ∧
    (∀ i<m,(texEpochIncomingSlotDatum hp E (y.tapeA (Aj+Int.ofNat i)) lane).2=decide (i<used)) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ l≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) l=texEpochIncomingSlotDatum hp E (c.tapeA z) l) ∧
    (∀ z,¬writesA z→y.tapeA z=c.tapeA z) ∧
    (∀ z,W≤z→z≤Bc-2 →texEpochLaneGuideRead D hg (y.tapeB z) lane.castSucc=decide (z=W+Int.ofNat used)) ∧
    (∀ z,∀ l,l≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) l=texEpochLaneGuideRead D hg (c.tapeB z) l) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,z<W∨W+Int.ofNat (6*m)<z→y.tapeB z=c.tapeB z) ∧ paid≤(n+13)*m := by
  intro clear emit cue seek back cross inlet a4 a6 T seed d paid R y
  have clearAddr (i : Nat) (hi : i≤6*m) : c.headB-Int.ofNat i=W+Int.ofNat (6*m-i) := by
    rw [atB]
    change W+((6*m:Nat):Int)-(i:Int)=W+((6*m-i:Nat):Int)
    omega
  have clearChart (i : Nat) (hi : i≤6*m) :
      texEpochRecordLeftRead hg (c.tapeB (c.headB-Int.ofNat i))=decide (i=6*m) := by
    rw [clearAddr i hi]
    exact (left _ (Nat.sub_le _ _)).trans (decide_eq_decide.mpr (by omega))
  let wLease:=fun z=>W≤z∧z≤W+Int.ofNat (6*m)
  have ownA : ownsA c.headA := by rw [atA]; simpa using (leaseA 0 mp).1
  obtain ⟨earlyCl,hitCl,aCl,bCl,visitCl,fieldsCl,zeroCl,offCl⟩:=
    texEpochActuallyClearsSelectedGuideSpan D hg lane c (6*m) entry clearChart ownsA ownsB wLease ownA
      (fun i hi=>by
        rw [clearAddr i hi]
        have bounds : W≤W+Int.ofNat (6*m-i) ∧ W+Int.ofNat (6*m-i)≤W+Int.ofNat (6*m) := by
          change W≤W+((6*m-i:Nat):Int) ∧ W+((6*m-i:Nat):Int)≤W+((6*m:Nat):Int)
          omega
        exact ⟨leaseB _ bounds.1 (Or.inr bounds.2),bounds⟩)
  let cl:=run clear c (6*m+1)
  have clB:cl.headB=W := by
    rw [bCl,clearAddr (6*m) le_rfl]
    simp
  let x:=phaseSpliceView (0:Fin 2) cl
  have xA:x.headA=Aj:=aCl.trans atA
  have xB:x.headB=W:=clB
  have xTape:x.tapeA=c.tapeA:=(visitCl _ le_rfl).1
  have xChart (i : Nat) (hi : i<m) :
      let w:=x.tapeA (x.headA+Int.ofNat i); (texEpochIncomingSlotDatum hp E w lane).2=decide (i<used) ∧ shortHigh w=decide (i+1=m) := by
    dsimp only; rw [xTape,xA]; exact prefixChart i hi
  have emitLeaseB (i : Nat) (hi : i≤used) : ownsB (x.headB+Int.ofNat i) := by
    rw [xB]
    have lower : W≤W+Int.ofNat i := by
      change W≤W+(i:Int)
      omega
    have upper : W+Int.ofNat i≤W+Int.ofNat (6*m) := by
      change W+(i:Int)≤W+((6*m:Nat):Int)
      omega
    exact leaseB _ lower (Or.inr upper)
  obtain ⟨earlyEm,hitEm,aEm,bEm,tapeEm,emitted,valid,visitEm,keepEm,otherEm,offEm⟩:=
    texOriginalActualWindowShiftEmits hp hd hh hr hg E lane shortHigh x rfl m used mp fit xChart
      ownsA ownsB writesA (fun i hi=>by rw [xA]; exact leaseA i hi) emitLeaseB
  let em:=run emit x m
  have measuredCl : TexOriginalMeasuredWriteBank clear c (6*m+1) cl ownsA ownsB :=
    ⟨by rw [hitCl]; intro t ht; rw [earlyCl t ht]; decide,rfl,fun t ht=>(visitCl t ht).2⟩
  have measuredEm : TexOriginalMeasuredWriteBank emit x m em ownsA ownsB :=
    ⟨by rw [hitEm]; intro t ht; rw [earlyEm t ht]; decide,rfl,visitEm⟩
  have joinEm:=texOriginalMeasuredWriteBankAppend clear emit c cl (0:Fin 2) em (6*m+1) m mp ownsA ownsB measuredCl measuredEm
  rw [hitCl] at joinEm
  let z:=phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 2 em)
  have zA:z.headA=Aj+Int.ofNat (m-1):=aEm.trans (by rw [xA])
  have zB:z.headB=W+Int.ofNat used:=bEm.trans (by rw [xB])
  have zRaw (v : Int):stationarySlotOld (texEpochRecordGuidePos hg) (z.tapeB v)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB v) := by
    change stationarySlotOld (texEpochRecordGuidePos hg) (em.tapeB v)=_
    rw [tapeEm]; exact (fieldsCl _ le_rfl v).1
  have zZero (v : Int) (lo:W≤v) (hi:v≤Bc-2):
      texEpochLaneGuideRead D hg (z.tapeB v) lane.castSucc=false := by
    change texEpochLaneGuideRead D hg (em.tapeB v) lane.castSucc=false
    rw [tapeEm]
    by_cases inside:v≤W+Int.ofNat (6*m)
    · let i:=(W+Int.ofNat (6*m)-v).toNat
      have cast:Int.ofNat i=W+Int.ofNat (6*m)-v:=Int.toNat_of_nonneg (by omega)
      have iCap:i≤6*m:=by
        have typed : (i:Int)=W+((6*m:Nat):Int)-v := cast
        omega
      have h:=zeroCl i iCap
      rw [atB,cast,show W+Int.ofNat (6*m)-(W+Int.ofNat (6*m)-v)=v by omega] at h
      exact h
    · have no : ¬wLease v := fun h=>inside h.2
      have off : x.tapeB v=c.tapeB v := offCl _ le_rfl v no
      rw [off]
      exact zeroOutside v (lt_of_not_ge inside) hi
  have zOwnB:= (visitEm m le_rfl).2
  have zOwnA:= (visitEm m le_rfl).1
  have zGrant:writesB z.headB:=by rw [zB]; exact grantB _ (by omega)
  obtain ⟨cueMode,cueA,cueB,cueTape,cueHere,cueOff,cueOther,cueLeft,cueRaw,cueVisit,_⟩:=
    texOriginalActualShiftRetainedCuePaid D hg lane true z rfl ownsA ownsB writesB zOwnA zOwnB zGrant
  let stamped:=run cue z 1
  have stampedMode : stamped.state=1 := cueMode
  have cueMeasured : TexOriginalMeasuredWriteBank cue z 1 stamped ownsA ownsB := by
    refine ⟨?_,rfl,cueVisit⟩
    intro t ht
    have eq:t=0:=by omega
    subst t
    change z.state≠stamped.state
    rw [stampedMode]
    change (0:Fin 2)≠1
    decide
  have joinCue:=texOriginalMeasuredWriteBankAppend a4 cue (phaseSpliceOldCfg 2 c) (phaseSpliceNewCfg 2 em) (0:Fin 2) stamped
    (6*m+1+m) 1 (by decide) ownsA ownsB joinEm cueMeasured
  rw [show (phaseSpliceNewCfg 2 em).state=3 from congrArg (phaseSpliceNewMode 2) hitEm] at joinCue
  let u:=phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 4 stamped)
  have uA:u.headA=Aj+Int.ofNat (m-1):=cueA.trans zA
  have uB:u.headB=W+Int.ofNat used:=cueB.trans zB
  have uLower : W≤u.headB := by
    rw [uB]
    change W≤W+(used:Int)
    omega
  have uChart (v : Int) (lo:u.headB≤v) (hi:v≤Bc-1):parentRight (u.tapeB v)=decide (v=Bc-1) := by
    exact (rightFactor _ _ ((cueRaw v).trans (zRaw v))).trans (rightChart v (uLower.trans lo) hi)
  have inRun:=texOriginalActualShiftFindsActiveStageInlet parentRight u rfl Aj W Bc m used n mp fit np uA uB layout uChart
      ownsA ownsB (cueVisit 1 le_rfl).1 nearA (fun v lo hi=>leaseB v (uLower.trans lo) (Or.inl hi))
  rw [uB] at inRun
  let out : Configuration 6 _ _:=⟨5,u.tapeA,u.tapeB,Aj+Int.ofNat m,Bc-2⟩
  have measuredIn : TexOriginalMeasuredWriteBank inlet (phaseSpliceView (0:Fin 6) (phaseSpliceNewCfg 4 stamped)) (d+1+1) out ownsA ownsB :=
    ⟨inRun.1.1,inRun.1.2.1,inRun.1.2.2⟩
  have joined:=texOriginalMeasuredWriteBankAppend a6 inlet (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    (phaseSpliceNewCfg 4 stamped) (0:Fin 6) out (6*m+1+m+1) (d+1+1) (by omega) ownsA ownsB joinCue measuredIn
  rw [show (phaseSpliceNewCfg 4 stamped).state=5 from congrArg (phaseSpliceNewMode 4) cueMode] at joined
  have result : y=phaseSpliceNewCfg 6 out:=joined.atStop
  have rawA:y.tapeA=em.tapeA:=by rw [result]; exact cueTape
  have rawB:y.tapeB=stamped.tapeB:=by
    rw [result]
    rfl
  rw [←result] at joined
  refine ⟨joined,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [result]
    rfl
  · rw [result]
    rfl
  · rw [result]
    rfl
  · intro i hi; rw [rawA]
    have h:=emitted i hi
    rw [xA,xB] at h
    exact h.trans (congrArg (fun w=>((texActualDetectorRawBLaneWord hp hd hh hr E w lane).1,true)) (fieldsCl _ le_rfl _).1)
  · intro i hi; rw [rawA]; simpa only [xA] using valid i hi
  · intro v; rw [rawA]; exact (keepEm m le_rfl v).trans (congrArg (texEpochIncomingSlotProtected hp) (congrFun xTape v))
  · intro l hl v; rw [rawA]; exact (otherEm m le_rfl l hl v).trans (congrArg (fun w=>texEpochIncomingSlotDatum hp E w l) (congrFun xTape v))
  · intro v no; rw [rawA]; exact (offEm m le_rfl v no).trans (congrFun xTape v)
  · intro v lo hi; rw [rawB]
    by_cases equal:v=W+Int.ofNat used
    · rw [equal,←zB,cueHere]
      exact (decide_eq_true rfl).symm
    · rw [cueOff v (by rw [zB]; exact equal),zZero v lo hi,decide_eq_false equal]
  · intro v l hl; rw [rawB]; exact (cueOther v l hl).trans (by change texEpochLaneGuideRead D hg (em.tapeB v) l=_; rw [tapeEm]; exact (fieldsCl _ le_rfl v).2.2 l hl)
  · intro v; rw [rawB]; exact (cueLeft v).trans (by change texEpochRecordLeftRead hg (em.tapeB v)=_; rw [tapeEm]; exact (fieldsCl _ le_rfl v).2.1)
  · intro v; rw [rawB]; exact (cueRaw v).trans (zRaw v)
  · intro v away
    have usedRange : W≤W+Int.ofNat used ∧ W+Int.ofNat used≤W+Int.ofNat (6*m) := by
      change W≤W+(used:Int) ∧ W+(used:Int)≤W+((6*m:Nat):Int)
      omega
    have ne : v≠z.headB := by
      rw [zB]
      intro eq
      rw [eq] at away
      exact away.elim (fun h=>not_lt_of_ge usedRange.1 h) (fun h=>not_lt_of_ge usedRange.2 h)
    rw [rawB,cueOff v ne]
    change em.tapeB v=c.tapeB v
    rw [tapeEm]
    exact offCl _ le_rfl v (fun h=>away.elim (fun lo=>not_lt_of_ge h.1 lo) (fun hi=>not_lt_of_ge h.2 hi))
  · have cap:=inRun.2
    dsimp [paid]
    rw [show (n+13)*m=(n+4)*m+9*m from Nat.add_mul (n+4) 9 m]
    omega

end TwoTapes.Physical.Preparation
