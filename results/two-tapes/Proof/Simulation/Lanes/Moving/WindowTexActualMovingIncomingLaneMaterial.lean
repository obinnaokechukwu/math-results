module
public import WindowTexActualMovingIncomingClearWAndReturnMaterial
public import WindowTexActualMovingOrientedIncomingLaneMountedMaterial
import WindowTexActualClearThenIncomingSpliceReceiptMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One complete actual incoming selected lane. The previous W
radius/fit guide is physically retired before reading the real
sign and authoring the literal child's selected left column.
The unique guide on the entire still-owned parent corridor is
derived from these two paid writers and genuine exterior zero;
all other guides, sign words, saved marker and original data
are held. -/
theorem texActualMovingIncomingLaneMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (low high slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    (slotFactor : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→slotLow x=slotLow y)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (W center : Int) (m h : Nat) (mp : 0<m)
    (v : TexActualVirtualRecordMaterial k g) (within : 2*m≤h ∧ h≤4*m)
    (atWall : c.headB=W+Int.ofNat (6*m))
    (signBit : texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat (8*m+1+lane.val))) (Fin.last k)=reverse)
    (headValue : texActualOrientedWindowColumnMaterial center m reverse h=v.head lane)
    (wChart : ∀ i≤6*m,texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) lane=
      (v.data lane (texActualOrientedWindowColumnMaterial center m reverse i),decide (texActualOrientedWindowColumnMaterial center m reverse i=v.head lane)))
    (short : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=m))
    (slotChart : ∀ i≤4*m,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=4*m))
    (wallChart : ∀ i≤6*m,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (spanLease : ∀ z,W≤z→z≤W+Int.ofNat (8*m+1+lane.val)→ ownsB z)
    (leftChart : ∀ i≤6*m,texEpochRecordLeftRead hg (c.tapeB (W+Int.ofNat i))=decide (i=0))
    (windowGrant : ∀ i≤6*m,writesB (W+Int.ofNat i))
    (rightLimit : Int)
    (outsideClean : ∀ z,W+Int.ofNat (6*m)<z→z≤rightLimit→texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=false)
    (grant : writesB (W+Int.ofNat (if reverse then h+2*m else h-2*m))) :
    let pair := signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) low high .right .stay true false
    let inlet := phaseSpliceTable (phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4))
      (texOriginalSignReserveFixedWalk (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) lane.val)
      (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin (lane.val+2))
    let read := phaseSpliceTable inlet (texOriginalActualSignReadRows (a:=TexActualSuccessShiftA p a) D hg)
      (phaseSpliceNewMode 8 (Fin.last (lane.val+1))) (0:Fin 3)
    let posId := phaseSpliceNewMode (8+(lane.val+2)) (1:Fin 3)
    let negId := phaseSpliceNewMode (8+(lane.val+2)) (2:Fin 3)
    let width := (((lane.val+2)+8)+2+12+4)
    let posTable := texActualMovingOrientedIncomingBranchTableMaterial hp hd hh hr hg D E lane false low high slotLow
    let negTable := texActualMovingOrientedIncomingBranchTableMaterial hp hd hh hr hg D E lane true low high slotLow
    let next := phaseSpliceTable (phaseSpliceTable read posTable posId (0:Fin width))
      negTable (phaseSpliceOldMode width negId) (0:Fin width)

    let clock := m+m+(m+m)+(lane.val+1)+1
    let _S := W+Int.ofNat (8*m+1+lane.val)
    let j := lane.val
    let d := j+1+(m+m+(m+m))+(6*m-h+1)
    let cue := W+Int.ofNat (if reverse then h+2*m else h-2*m)
    let far := texActualDetectorCaptureAddress reverse cue (4*m)
    let paid := d+(4*m+1+(4*m+1))+(4*m+1+((W+Int.ofNat (6*m)-far).toNat+1))
    let clear := phaseSpliceTable (texEpochClearSelectedStationaryGuideTable (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) D hg lane)
      (texActualMovingWHighRightRows (a:=TexActualSuccessShiftA p a) (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)))
      (1:Fin 2) (0:Fin 2)
    let clearClock := (6*m+1)+(6*m+1)
    let clearStop := phaseSpliceNewMode 2 (1:Fin 2)
    let T := phaseSpliceTable clear next clearStop 0
    let seed := phaseSpliceOldCfg (8+(lane.val+2)+3+width+width) (phaseSpliceOldCfg 2 c)
    let R := run T seed
    let y := R (clearClock+clock+paid)
    let localStop := phaseSpliceNewMode ((((lane.val+2)+8)+2)+12) (phaseSpliceNewMode 2 (1:Fin 2))
    let posStop := phaseSpliceNewMode 4 (phaseSpliceOldMode width (phaseSpliceNewMode (8+(lane.val+2)+3) localStop))
    let negStop := phaseSpliceNewMode 4 (phaseSpliceNewMode (8+(lane.val+2)+3+width) localStop)
    (∀ t<clearClock+clock+paid,(R t).state≠posStop ∧ (R t).state≠negStop) ∧
    y.state=(if reverse then negStop else posStop) ∧
    y.headA=c.headA ∧ y.headB=W+Int.ofNat (6*m) ∧
    texEpochLaneGuideRead D hg (y.tapeB cue) lane.castSucc=true ∧
    (∀ i≤4*m,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) lane=
      (v.data lane (v.head lane+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m))) ∧
    (∀ z,W≤z→z≤rightLimit→texEpochLaneGuideRead D hg (y.tapeB z) lane.castSucc=decide (z=cue)) ∧
    (∀ z,z<W ∨ W+Int.ofNat (6*m)<z→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ i,i≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) i=texEpochLaneGuideRead D hg (c.tapeB z) i) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ i≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) i=texEpochIncomingSlotDatum hp E (c.tapeA z) i) ∧
    (∀ t≤clearClock+clock+paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro pair inlet read posId negId width posTable negTable next clock S j d cue far paid clear clearClock clearStop T seed R y localStop posStop negStop
  have clearLease (z : Int) (lo : W≤z) (hi : z≤W+Int.ofNat (6*m)) : ownsB z ∧ writesB z := by
    let i := (z-W).toNat
    have cast : (i:Int)=z-W := Int.toNat_of_nonneg (by omega)
    have ib : i≤6*m := by change z≤W+((6*m:Nat):Int) at hi; omega
    have pose : z=W+Int.ofNat i := by change z=W+(i:Int); omega
    refine ⟨spanLease z lo (by change z≤W+((8*m+1+lane.val:Nat):Int); change z≤W+((6*m:Nat):Int) at hi; omega),?_⟩
    rw [pose]; exact windowGrant i ib
  have park : ownsA c.headA := by simpa using (leaseA 0 (Nat.zero_le _)).1
  obtain ⟨clearEarly,clearState,ca,cb,cta,czero,cfields,coff,cvisits⟩ :=
    texActualMovingIncomingClearsOldRadius D hg lane c entry W m atWall leftChart wallChart ownsA ownsB writesB park clearLease
  let cleared := run clear (phaseSpliceOldCfg 2 c) clearClock
  let x := phaseSpliceView (0:Fin 2) cleared
  have raw (i : Nat) (hi : i≤6*m) : texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB (W+Int.ofNat i))) lane=
      (v.data lane (texActualOrientedWindowColumnMaterial center m reverse i),decide (texActualOrientedWindowColumnMaterial center m reverse i=v.head lane)) := by
    rw [show stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB (W+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i)) from (cfields _).1]
    exact wChart i hi
  have wallNow (i : Nat) (hi : i≤6*m) : texEpochLaneGuideRead D hg (x.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m) := by
    have ne : (Fin.last k : Fin (k+1))≠lane.castSucc := by
      intro eq; have v:=congrArg Fin.val eq; have lim:=lane.isLt; change k=lane.val at v; omega
    exact ((cfields _).2.2 _ ne).trans (wallChart i hi)
  have xs : x.headB=W+Int.ofNat (6*m) := cb.trans atWall
  have signNow : texEpochLaneGuideRead D hg (x.tapeB S) (Fin.last k)=reverse := by
    change texEpochLaneGuideRead D hg (cleared.tapeB S) (Fin.last k)=reverse
    rw [coff S (Or.inr (by change W+((6*m:Nat):Int)<W+((8*m+1+lane.val:Nat):Int); omega))]
    exact signBit
  have shortNow (i : Nat) (hi : i<m) : let w:=x.tapeA (x.headA+Int.ofNat i)
      low w=decide (i=0) ∧ high w=decide (i+1=m) := by rw [show x.tapeA=c.tapeA from cta,show x.headA=c.headA from ca]; exact short i hi
  have aNow (i : Nat) (hi : i≤4*m) : slotLow (x.tapeA (x.headA+Int.ofNat i))=decide (i=0) := by
    rw [show x.tapeA=c.tapeA from cta,show x.headA=c.headA from ca]; exact slotChart i hi
  have capNow (i : Nat) (hi : i≤4*m) : texEpochSlotOneWindowCap (x.tapeA (x.headA+Int.ofNat i))=decide (i=4*m) := by
    rw [show x.tapeA=c.tapeA from cta,show x.headA=c.headA from ca]; exact cap i hi
  obtain ⟨inEarly,inState,ia,ib,icue,idata,ioff,iother,ileft,iraw,iprotected,ilane,ivisits⟩ :=
    texActualMovingOrientedIncomingLaneMountedMaterial hp hd hh hr hg D E lane reverse low high slotLow slotFactor x rfl W center m h mp
      v within xs signNow headValue raw shortNow aNow capNow wallNow ownsA ownsB writesA writesB
      (fun i hi=>by rw [show x.headA=c.headA from ca]; exact leaseA i hi) spanLease grant
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst clear next clearStop 0 (phaseSpliceOldCfg 2 c) clearClock clearState clearEarly
  let seedNext := phaseSpliceView (0:Fin (8+(lane.val+2)+3+width+width)) cleared
  let ending := run next seedNext (clock+paid)
  let nextWidth := 8+(lane.val+2)+3+width+width
  let posLocal := phaseSpliceOldMode width (phaseSpliceNewMode (8+(lane.val+2)+3) localStop)
  let negLocal := phaseSpliceNewMode (8+(lane.val+2)+3+width) localStop
  have preRun : ∀ t≤clearClock,R t=phaseSpliceOldCfg nextWidth (run clear (phaseSpliceOldCfg 2 c) t) := pre
  have postRun : ∀ i,0<i→R (clearClock+i)=phaseSpliceNewCfg 4 (run next seedNext i) := by
    intro i ip
    have h := post (i-1)
    rw [show i-1+1=i by omega] at h
    exact h
  have nextEarly : ∀ i<clock+paid,(run next seedNext i).state≠posLocal ∧ (run next seedNext i).state≠negLocal := inEarly
  have nextVisits : ∀ i≤clock+paid,ownsA (run next seedNext i).headA ∧ ownsB (run next seedNext i).headB := ivisits
  have positive : 0<clock+paid := by
    dsimp [clock,paid]
    omega
  obtain ⟨firstness,endAt,allVisits⟩ :=
    texActualClearThenIncomingSpliceReceiptMaterial R (run clear (phaseSpliceOldCfg 2 c)) (run next seedNext)
      posLocal negLocal clearClock (clock+paid) positive ownsA ownsB preRun postRun nextEarly cvisits nextVisits
  have timeAssoc : clearClock+clock+paid=clearClock+(clock+paid) := Nat.add_assoc _ _ _
  have endExact : y=phaseSpliceNewCfg 4 ending := by
    change R (clearClock+clock+paid)=phaseSpliceNewCfg 4 ending
    rw [timeAssoc]
    exact endAt
  have firstExact : ∀ t<clearClock+clock+paid,(R t).state≠posStop ∧ (R t).state≠negStop := by
    intro t ht
    exact firstness t (by rw [←timeAssoc]; exact ht)
  have visitExact : ∀ t≤clearClock+clock+paid,ownsA (R t).headA ∧ ownsB (R t).headB := by
    intro t ht
    exact allVisits t (by rw [←timeAssoc]; exact ht)
  have stateNow : ending.state=if reverse then negLocal else posLocal := inState
  have cueBound : W≤cue ∧ cue≤W+Int.ofNat (6*m) := by
    have lim : (if reverse then h+2*m else h-2*m)≤6*m := by split <;> omega
    change W≤W+((if reverse then h+2*m else h-2*m:Nat):Int) ∧ W+((if reverse then h+2*m else h-2*m:Nat):Int)≤W+((6*m:Nat):Int)
    omega
  have cueNow : texEpochLaneGuideRead D hg (ending.tapeB cue) lane.castSucc=true := icue
  have xTapeA : x.tapeA=c.tapeA := cta
  rw [endExact]
  refine ⟨firstExact,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,visitExact⟩
  · change phaseSpliceNewMode 4 ending.state=if reverse then phaseSpliceNewMode 4 negLocal else phaseSpliceNewMode 4 posLocal
    rw [stateNow]
    split <;> rfl
  · exact ia.trans ca
  · exact ib
  · exact cueNow
  · intro i hi; rw [←ca]; exact idata i hi
  · intro z lo hi
    by_cases atCue : z=cue
    · rw [atCue]
      change texEpochLaneGuideRead D hg (ending.tapeB cue) lane.castSucc=decide (cue=cue)
      exact cueNow.trans (decide_eq_true rfl).symm
    · rw [show decide (z=cue)=false from decide_eq_false_iff_not.mpr atCue]
      have unchanged : ending.tapeB z=x.tapeB z := ioff z atCue
      change texEpochLaneGuideRead D hg (ending.tapeB z) lane.castSucc=false
      rw [unchanged]
      by_cases inside : z≤W+Int.ofNat (6*m)
      · let i:=(z-W).toNat
        have cast : (i:Int)=z-W := Int.toNat_of_nonneg (by omega)
        have pose : z=W+Int.ofNat i := by change z=W+(i:Int); omega
        have lim : i≤6*m := by change z≤W+((6*m:Nat):Int) at inside; omega
        rw [pose]; exact czero i lim
      · have clearOff : x.tapeB z=c.tapeB z := coff z (Or.inr (by omega))
        rw [clearOff]
        exact outsideClean z (by omega) hi
  · intro z away
    have ne : z≠cue := by intro h; subst z; exact away.elim (fun h=>not_lt_of_ge cueBound.1 h) (fun h=>not_lt_of_ge cueBound.2 h)
    exact (ioff z ne).trans (coff z away)
  · intro z i hi; exact (iother z i hi).trans ((cfields z).2.2 i hi)
  · intro z; exact (ileft z).trans ((cfields z).2.1)
  · intro z; exact (iraw z).trans ((cfields z).1)
  · intro z
    change texEpochIncomingSlotProtected hp (ending.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)
    have obs : texEpochIncomingSlotProtected hp (ending.tapeA z)=texEpochIncomingSlotProtected hp (x.tapeA z) := iprotected z
    exact obs.trans (congrArg (fun (w : Fin (TexActualSuccessShiftA p a))=>texEpochIncomingSlotProtected hp w) (congrFun xTapeA z))
  · intro i hi z
    change texEpochIncomingSlotDatum hp E (ending.tapeA z) i=texEpochIncomingSlotDatum hp E (c.tapeA z) i
    have obs : texEpochIncomingSlotDatum hp E (ending.tapeA z) i=texEpochIncomingSlotDatum hp E (x.tapeA z) i := ilane i hi z
    exact obs.trans (congrArg (fun (w : Fin (TexActualSuccessShiftA p a))=>texEpochIncomingSlotDatum hp E w i) (congrFun xTapeA z))

end TwoTapes.Physical.Preparation
