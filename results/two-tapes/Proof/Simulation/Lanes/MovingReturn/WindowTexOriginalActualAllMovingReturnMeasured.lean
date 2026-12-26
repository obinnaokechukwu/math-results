module
public import WindowTexActualMovingReturnPrefixChartCostMaterial
public import WindowTexOriginalActualOrientedReturnLaneMounted
public import WindowTexActualFixedLanePrefixMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Advance exactly one lane of the fixed returned controller.
All stage data come from the same actually read-back child
record; the actual sign shelf remains physical, and unique cue
data are inherited only from the actual already-authoring prefix. -/
theorem texOriginalActualMovingReturnAdvance {p a b k r g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    (Aj W limit : Int) (m : Nat) (mp : 0<m) (head : Fin k → Nat) (sign : Fin k → Bool)
    (center : Fin k → Int) (v out : TexActualVirtualRecordMaterial k g)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (start : Nat)
    (rows : List (Fin k  →  Fin g)) (actual : texActualVirtualRun source m start v=some (out,rows))
    (base x : Configuration (texOriginalMovingReturnUniformCount k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (j : Fin k)
    (chart : TexOriginalMovingReturnPrefix hp hd hh hr E D hg (⟨0,by unfold texOriginalMovingReturnUniformCount; omega⟩ : Fin (texOriginalMovingReturnUniformCount k)) Aj W limit m head sign center v out base j.val x)
    (within : ∀ l,2*m≤head l ∧ head l≤4*m)
    (headValue : ∀ l,texActualOrientedWindowColumnMaterial (center l) m (sign l) (head l)=v.head l)
    (signChart : ∀ l,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l)
    (limitChart : ∀ l : Fin k,W+Int.ofNat (8*m+1+l.val)≤limit)
    (short : ∀ i<m,let w:=base.tapeA (Aj+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=m))
    (slot : ∀ i≤4*m,slotLow (base.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (base.tapeA (Aj+Int.ofNat i))=decide (i=4*m))
    (wall : ∀ i≤6*m,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (stage : ∀ l i,i≤4*m → texEpochIncomingSlotDatum hp E (base.tapeA (Aj+Int.ofNat i)) l=
      (out.data l (v.head l+Int.ofNat i-Int.ofNat (2*m)),decide (v.head l+Int.ofNat i-Int.ofNat (2*m)=out.head l)))
    (ownsA ownsB writesGuide writesB : Int  →  Prop)
    (leaseA : ∀ i≤4*m,ownsA (Aj+Int.ofNat i))
    (leaseB : ∀ l : Fin k,∀ z,W≤z → z≤W+Int.ofNat (8*m+1+l.val) → ownsB z)
    (guideGrant : ∀ i≤6*m,writesGuide (W+Int.ofNat i))
    (writeGrant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let T := texOriginalActualMovingReturnPaddedLane hp hd hh hr hg D E j low high slotLow
    let q := texOriginalMovingReturnUniformCount k
    let P : Fin q := ⟨q-2,by unfold q texOriginalMovingReturnUniformCount; omega⟩
    let N : Fin q := ⟨q-1,by unfold q texOriginalMovingReturnUniformCount; omega⟩
    let paid := texActualMovingReturnLaneCostMaterial W m (head j) j.val (sign j)
    0<paid ∧ ((run T x paid).state=P ∨ (run T x paid).state=N) ∧
      (∀ t<paid,(run T x t).state≠P ∧ (run T x t).state≠N) ∧
      (∀ t≤paid,ownsA (run T x t).headA ∧ ownsB (run T x t).headB) ∧
      TexOriginalMovingReturnPrefix hp hd hh hr E D hg (⟨0,by unfold texOriginalMovingReturnUniformCount; omega⟩ : Fin (texOriginalMovingReturnUniformCount k)) Aj W limit m head sign center v out base (j.val+1)
        (phaseSpliceView (⟨0,by unfold texOriginalMovingReturnUniformCount; omega⟩ : Fin (texOriginalMovingReturnUniformCount k)) (run T x paid)) := by
  intro T q P N paid
  let c : Configuration 2 (TexActualSuccessShiftA p a) _ := phaseSpliceView 0 x
  let cueAddr := W+Int.ofNat (if sign j then head j+2*m else head j-2*m)
  let S := W+Int.ofNat (8*m+1+j.val)
  have cueWithin : (if sign j then head j+2*m else head j-2*m)≤6*m := by
    have h:=within j
    cases sign j <;> simp <;> omega
  have cueLo : W≤cueAddr := by dsimp [cueAddr]; have nn:=Int.natCast_nonneg (if sign j then head j+2*m else head j-2*m); omega
  have cuesNow (z : Int) (lo : cueAddr≤z) (hi : z≤S) :
      texEpochLaneGuideRead D hg (c.tapeB z) j.castSucc=decide (z=cueAddr) := by
    change texEpochLaneGuideRead D hg (x.tapeB z) j.castSucc=_
    rw [chart.cues j z (le_trans cueLo lo) (le_trans hi (limitChart j)),ite_eq_right (Nat.lt_irrefl _)]
  have oldW (i : Nat) (hi : i≤6*m) :
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) j=
      (v.data j (texActualOrientedWindowColumnMaterial (center j) m (sign j) i),
       decide (texActualOrientedWindowColumnMaterial (center j) m (sign j) i=v.head j)) := by
    have h := chart.words j i hi
    dsimp only at h
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    exact h
  have signNow : texEpochLaneGuideRead D hg (c.tapeB S) (Fin.last k)=sign j :=
    (chart.wallB S).trans (signChart j)
  have shortNow (i : Nat) (hi : i<m) : let w:=c.tapeA (c.headA+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=m) := by
    change low (x.tapeA (x.headA+Int.ofNat i))=_ ∧ high (x.tapeA (x.headA+Int.ofNat i))=_
    rw [chart.a,chart.tapeA]; exact short i hi
  have stageNow (i : Nat) (hi : i≤4*m) : texEpochIncomingSlotDatum hp E (c.tapeA (c.headA+Int.ofNat i)) j=
      (out.data j (v.head j+Int.ofNat i-Int.ofNat (2*m)),decide (v.head j+Int.ofNat i-Int.ofNat (2*m)=out.head j)) := by
    change texEpochIncomingSlotDatum hp E (x.tapeA (x.headA+Int.ofNat i)) j=_
    rw [chart.a,chart.tapeA]; exact stage j i hi
  obtain ⟨first,mode,headA',headB',ta,data,erased,ownOther,other,left,otherData,off,visits⟩ :=
    texOriginalActualOrientedReturnLaneMounted hp hd hh hr hg D E j (sign j) slotLow c rfl W (center j) m (head j) mp
      v out source start rows actual (within j) (headValue j) chart.b signNow low high shortNow cuesNow oldW
      (fun i hi=>(chart.wallB _).trans (wall i hi)) stageNow
      (fun i hi=>by change texEpochSlotOneWindowCap (x.tapeA (x.headA+Int.ofNat i))=_; rw [chart.a,chart.tapeA]; exact cap i hi)
      (fun i hi=>by change slotLow (x.tapeA (x.headA+Int.ofNat i))=_; rw [chart.a,chart.tapeA]; exact slot i hi)
      ownsA ownsB writesGuide writesB (fun i hi=>by change ownsA (x.headA+Int.ofNat i); rw [chart.a]; exact leaseA i hi)
      (leaseB j) (guideGrant _ cueWithin) writeGrant
  let rawTable := texOriginalActualMovingReturnLaneTable hp hd hh hr hg D E j low high slotLow
  let rawZero : Fin (texOriginalMovingReturnModeCount j.val) := ⟨0,by unfold texOriginalMovingReturnModeCount; omega⟩
  let uniformZero : Fin q := ⟨0,by unfold q texOriginalMovingReturnUniformCount; omega⟩
  let rawSeed : Configuration (texOriginalMovingReturnModeCount j.val) (TexActualSuccessShiftA p a) _ :=
    ⟨rawZero,x.tapeA,x.tapeB,x.headA,x.headB⟩
  let ps := texOriginalMovingReturnPositiveStop j.val
  let ns := texOriginalMovingReturnNegativeStop j.val
  have hit : (run rawTable rawSeed paid).state=ps ∨ (run rawTable rawSeed paid).state=ns := by
    rw [show (run rawTable rawSeed paid).state=(if sign j then ns else ps) from mode]
    cases sign j <;> simp
  obtain ⟨replay,early,atStop,vis⟩ := texOriginalPadTwoMeasured (texOriginalMovingReturnFits j) ps ns
    (texOriginalMovingReturnStopsDistinct j.val) rawTable rawSeed paid first hit ownsA ownsB visits
  let embed := fun z : Configuration (texOriginalMovingReturnModeCount j.val) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) =>
    (⟨texOriginalPadTwoMode (texOriginalMovingReturnFits j) ps ns z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ :
      Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
  have p0 : rawZero≠ps := by
    intro eq; have val:=congrArg Fin.val eq
    dsimp [rawZero,ps,texOriginalMovingReturnPositiveStop,phaseSpliceOldMode,phaseSpliceNewMode] at val; omega
  have n0 : rawZero≠ns := by
    intro eq; have val:=congrArg Fin.val eq
    dsimp [rawZero,ns,texOriginalMovingReturnNegativeStop,phaseSpliceNewMode] at val; omega
  have same : embed rawSeed=x := by
    have eta : x=⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ := by cases x; rfl
    rw [eta,chart.mode]
    dsimp [embed,rawSeed]
    rw [show texOriginalPadTwoMode (texOriginalMovingReturnFits j) ps ns rawZero=uniformZero by
      unfold texOriginalPadTwoMode; rw [ite_eq_right p0,ite_eq_right n0]]
  change ∀ t≤paid,run T (embed rawSeed) t=embed (run rawTable rawSeed t) at replay
  change ∀ t<paid,(run T (embed rawSeed) t).state≠P ∧ (run T (embed rawSeed) t).state≠N at early
  change (run T (embed rawSeed) paid).state=P ∨ (run T (embed rawSeed) paid).state=N at atStop
  change ∀ t≤paid,ownsA (run T (embed rawSeed) t).headA ∧ ownsB (run T (embed rawSeed) t).headB at vis
  rw [same] at replay early atStop vis
  refine ⟨by dsimp [paid,texActualMovingReturnLaneCostMaterial]; omega,atStop,early,vis,?_⟩
  let y := phaseSpliceView uniformZero (run T x paid)
  let result := run rawTable rawSeed paid
  have real : run T x paid=embed result := replay paid le_rfl
  have ya : y.headA=result.headA := congrArg Configuration.headA real
  have yb : y.headB=result.headB := congrArg Configuration.headB real
  have yt : y.tapeA=result.tapeA := congrArg Configuration.tapeA real
  have yu : y.tapeB=result.tapeB := congrArg Configuration.tapeB real
  have writeInside (i : Nat) (hi : i≤4*m) :
      W≤texActualDetectorCaptureAddress (sign j) cueAddr i ∧ texActualDetectorCaptureAddress (sign j) cueAddr i≤W+Int.ofNat (6*m) := by
    obtain ⟨l,bound,pose,_⟩:=texActualMovingOrientedChildCoordinatesFromMarkMaterial W (center j) (v.head j) m (head j)
      (sign j) (within j) (headValue j) i hi
    change texActualDetectorCaptureAddress (sign j) cueAddr i=W+Int.ofNat l at pose
    rw [pose]
    exact ⟨by have nn : 0≤Int.ofNat l := Int.natCast_nonneg l; omega,Int.add_le_add_left (Int.ofNat_le.mpr bound) W⟩
  refine ⟨rfl,ya.trans (headA'.trans chart.a),yb.trans headB',yt.trans (ta.trans chart.tapeA),?_,?_,?_,?_,?_⟩
  · intro z; rw [yu]; exact (left z).trans (chart.leftB z)
  · intro z; rw [yu]
    have different : (Fin.last k : Fin (k+1))≠j.castSucc := by
      intro eq; have v:=congrArg Fin.val eq; have lim:=j.isLt; change k=j.val at v; omega
    exact (other z _ different).trans (chart.wallB z)
  · intro z away; rw [yu]
    have outside (i : Nat) (hi : i≤4*m) : z≠texActualDetectorCaptureAddress (sign j) cueAddr i := by
      intro eq; rw [eq] at away
      exact away.elim (fun h=>not_lt_of_ge (writeInside i hi).1 h) (fun h=>not_lt_of_ge (writeInside i hi).2 h)
    exact (off z outside).trans (chart.outsideB z away)
  · intro l z lo hi
    rw [yu]
    by_cases sameLane : l=j
    · subst l; rw [ite_eq_left (by omega : j.val<j.val+1)]
      by_cases atCue : z=cueAddr
      · rw [atCue]; exact erased
      · have kept : texEpochLaneGuideRead D hg (result.tapeB z) j.castSucc=texEpochLaneGuideRead D hg (x.tapeB z) j.castSucc := ownOther z atCue
        rw [kept,chart.cues j z lo hi,ite_eq_right (Nat.lt_irrefl _)]
        exact decide_eq_false_iff_not.mpr atCue
    · have ne : l.castSucc≠j.castSucc := by
        intro eq
        apply sameLane
        apply Fin.ext
        exact congrArg (fun i : Fin (k+1) => i.val) eq
      have kept : texEpochLaneGuideRead D hg (result.tapeB z) l.castSucc=texEpochLaneGuideRead D hg (x.tapeB z) l.castSucc := other z _ ne
      rw [kept,chart.cues l z lo hi]
      have idx : l.val<j.val ↔ l.val<j.val+1 := by have neq:l.val≠j.val:=fun e=>sameLane (Fin.ext e); omega
      by_cases before : l.val<j.val
      · rw [ite_eq_left before,ite_eq_left (idx.mp before)]
      · rw [ite_eq_right before,ite_eq_right (fun h=>before (idx.mpr h))]
  · intro l i hi
    dsimp only
    rw [yu]
    by_cases sameLane : l=j
    · subst l; rw [ite_eq_left (by omega : j.val<j.val+1)]; exact data i hi
    · have kept : texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (result.tapeB (W+Int.ofNat i))) l =
          texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB (W+Int.ofNat i))) l := otherData l sameLane _
      rw [kept]
      have old := chart.words l i hi
      dsimp only at old
      have idx : l.val<j.val ↔ l.val<j.val+1 := by have neq:l.val≠j.val:=fun e=>sameLane (Fin.ext e); omega
      by_cases before : l.val<j.val
      · rw [ite_eq_left before] at old
        rw [ite_eq_left (idx.mp before)]
        exact old
      · rw [ite_eq_right before] at old
        rw [ite_eq_right (fun h=>before (idx.mpr h))]
        exact old

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual fixed all-lane returned sweep. The completed
physical signed W contains the strict child's true virtual exit
data and unique head marks on each lane. Every selected child's
temporary lane cue is retired; all original A stage words and
the actual sign/saved/nonlogical/recordLeft custody survive.
This does not assume the desired post-child window chart. -/
theorem texOriginalActualAllMovingReturnMeasured {p a b k r g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    (Aj W limit : Int) (m : Nat) (mp : 0<m) (head : Fin k → Nat) (sign : Fin k → Bool)
    (center : Fin k → Int) (v out : TexActualVirtualRecordMaterial k g)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (start : Nat)
    (rows : List (Fin k  →  Fin g)) (actual : texActualVirtualRun source m start v=some (out,rows))
    (base : Configuration (texOriginalMovingReturnUniformCount k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (hk : 0<k) (entry : base.state=⟨0,by unfold texOriginalMovingReturnUniformCount; omega⟩) (atA : base.headA=Aj) (atB : base.headB=W+Int.ofNat (6*m))
    (oldW : ∀ l i,i≤6*m → texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB (W+Int.ofNat i))) l=
      (v.data l (texActualOrientedWindowColumnMaterial (center l) m (sign l) i),
       decide (texActualOrientedWindowColumnMaterial (center l) m (sign l) i=v.head l)))
    (cues : ∀ l z,W≤z → z≤limit → texEpochLaneGuideRead D hg (base.tapeB z) l.castSucc=
      decide (z=W+Int.ofNat (if sign l then head l+2*m else head l-2*m)))
    (within : ∀ l,2*m≤head l ∧ head l≤4*m)
    (headValue : ∀ l,texActualOrientedWindowColumnMaterial (center l) m (sign l) (head l)=v.head l)
    (signChart : ∀ l,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l)
    (limitChart : ∀ l : Fin k,W+Int.ofNat (8*m+1+l.val)≤limit)
    (short : ∀ i<m,let w:=base.tapeA (Aj+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=m))
    (slot : ∀ i≤4*m,slotLow (base.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (base.tapeA (Aj+Int.ofNat i))=decide (i=4*m))
    (wall : ∀ i≤6*m,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (stage : ∀ l i,i≤4*m → texEpochIncomingSlotDatum hp E (base.tapeA (Aj+Int.ofNat i)) l=
      (out.data l (v.head l+Int.ofNat i-Int.ofNat (2*m)),decide (v.head l+Int.ofNat i-Int.ofNat (2*m)=out.head l)))
    (ownsA ownsB writesGuide writesB : Int  →  Prop)
    (leaseA : ∀ i≤4*m,ownsA (Aj+Int.ofNat i))
    (leaseB : ∀ l : Fin k,∀ z,W≤z → z≤W+Int.ofNat (8*m+1+l.val) → ownsB z)
    (guideGrant : ∀ i≤6*m,writesGuide (W+Int.ofNat i))
    (writeGrant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let _banks := fun j : Fin k=>texOriginalActualMovingReturnPaddedLane hp hd hh hr hg D E j low high slotLow
    let q := texOriginalMovingReturnUniformCount k
    let P : Fin q := ⟨q-2,by unfold q texOriginalMovingReturnUniformCount; omega⟩
    let N : Fin q := ⟨q-1,by unfold q texOriginalMovingReturnUniformCount; omega⟩
    let T := texOriginalActualAllMovingReturnTable hk hp hd hh hr hg D E low high slotLow
    let seed := texActualFixedLanePrefixSeedMaterial base (k-1)
    let cost := fun j : Fin k=>texActualMovingReturnLaneCostMaterial W m (head j) j.val (sign j)
    let paid := texActualLaneClockMaterial cost k
      let R := run T seed
      let y := R paid
      paid≤k*(26*m+2*k+8) ∧ (∀ l,0<cost l) ∧
      TexOriginalMovingReturnPrefix hp hd hh hr E D hg (⟨0,by unfold q texOriginalMovingReturnUniformCount; omega⟩:Fin q) Aj W limit m head sign center v out base k (phaseSpliceView (⟨0,by unfold q texOriginalMovingReturnUniformCount; omega⟩:Fin q) y) ∧
      (∀ l i,i≤6*m → let z:=texActualOrientedWindowColumnMaterial (center l) m (sign l) i;
        texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (W+Int.ofNat i))) l=
          (out.data l z,decide (z=out.head l))) ∧
      (∀ l : Fin k,∀ z,W≤z → z≤limit → texEpochLaneGuideRead D hg (y.tapeB z) l.castSucc=false) ∧
      (y.state=phaseSpliceNewMode (q*(k-1)) P ∨ y.state=phaseSpliceNewMode (q*(k-1)) N) ∧
      (∀ t<paid,(R t).state≠phaseSpliceNewMode (q*(k-1)) P ∧ (R t).state≠phaseSpliceNewMode (q*(k-1)) N) ∧
      (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro banks q P N T seed cost paid R y
  let launch : Fin q := ⟨0,by unfold q texOriginalMovingReturnUniformCount; omega⟩
  let I := TexOriginalMovingReturnPrefix hp hd hh hr E D hg launch Aj W limit m head sign center v out base
  have initial : I 0 base := by
    refine ⟨entry,atA,atB,rfl,fun _=>rfl,fun _=>rfl,fun _ _=>rfl,?_,?_⟩
    · intro l z lo hi; rw [ite_eq_right (Nat.not_lt_zero _)]; exact cues l z lo hi
    · intro l i hi; dsimp only; rw [ite_eq_right (Nat.not_lt_zero _)]; exact oldW l i hi
  have step (j : Fin k) (x : Configuration q (TexActualSuccessShiftA p a) _) (hx : I j.val x) :
      0<cost j ∧
      ((run (banks j) x (cost j)).state=P ∨ (run (banks j) x (cost j)).state=N) ∧
      (∀ t<cost j,(run (banks j) x t).state≠P ∧ (run (banks j) x t).state≠N) ∧
      (∀ t≤cost j,ownsA (run (banks j) x t).headA ∧ ownsB (run (banks j) x t).headB) ∧
      I (j.val+1) (phaseSpliceView launch (run (banks j) x (cost j))) :=
    texOriginalActualMovingReturnAdvance hp hd hh hr hg D E low high slotLow Aj W limit m mp head sign center v out
      source start rows actual base x j hx within headValue signChart limitChart short slot cap wall stage ownsA ownsB writesGuide writesB
      leaseA leaseB guideGrant writeGrant
  have charts (n : Nat) (hn : n≤k) : I n (texActualLaneStartMaterial banks launch cost base n) := by
    induction n with
    | zero => exact initial
    | succ n ih =>
      have live : n<k := by omega
      let j : Fin k:=⟨n,live⟩
      let x:=texActualLaneStartMaterial banks launch cost base n
      have h := step j x (ih (by omega))
      unfold texActualLaneStartMaterial
      rw [dite_eq_left live]
      exact h.2.2.2.2
  have pos (j : Fin k) : 0<cost j :=
    (step j (texActualLaneStartMaterial banks launch cost base j.val) (charts j.val j.isLt.le)).1
  have measured (j : Fin k) :
      let x:=texActualLaneStartMaterial banks launch cost base j.val
      ((run (banks j) x (cost j)).state=P ∨ (run (banks j) x (cost j)).state=N) ∧
      (∀ t<cost j,(run (banks j) x t).state≠P ∧ (run (banks j) x t).state≠N) ∧
      (∀ t≤cost j,ownsA (run (banks j) x t).headA ∧ ownsB (run (banks j) x t).headB) := by
    let x:=texActualLaneStartMaterial banks launch cost base j.val
    have h := step j x (charts _ j.isLt.le)
    exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
  have capCost (j : Fin k) : cost j≤26*m+2*k+8 := by
    have h := texActualMovingReturnLaneCostBoundMaterial W m (head j) j.val (sign j) (within j)
    have lim := j.isLt
    change cost j≤26*m+2*j.val+8 at h
    omega
  have clockBound (n : Nat) (hn : n≤k) :
      texActualLaneClockMaterial cost n≤n*(26*m+2*k+8) := by
    induction n with
    | zero => simp [texActualLaneClockMaterial]
    | succ n ih =>
      have live : n<k := by omega
      unfold texActualLaneClockMaterial
      rw [dite_eq_left live]
      calc
        texActualLaneClockMaterial cost n+cost ⟨n,live⟩ ≤ n*(26*m+2*k+8)+(26*m+2*k+8) :=
          Nat.add_le_add (ih (by omega)) (capCost ⟨n,live⟩)
        _ = (n+1)*(26*m+2*k+8) := (Nat.succ_mul n (26*m+2*k+8)).symm
  obtain ⟨pose,hit,early,visits⟩ := texActualFixedLanePrefixMeasuredMaterial banks P N launch cost pos base ownsA ownsB measured
    (k-1) (by omega)
  have lastEq : k-1+1=k := by omega
  have clockEq : texActualLaneClockMaterial cost k=texActualLaneClockMaterial cost (k-1+1) :=
    congrArg (texActualLaneClockMaterial cost) lastEq.symm
  have endPose : y=phaseSpliceNewCfg (q*(k-1))
      (run (banks ⟨k-1,by omega⟩) (texActualLaneStartMaterial banks launch cost base (k-1))
        (cost ⟨k-1,by omega⟩)) := by
    change R (texActualLaneClockMaterial cost k)=_
    rw [clockEq]
    exact pose
  have startEq : texActualLaneStartMaterial banks launch cost base (k-1+1)=texActualLaneStartMaterial banks launch cost base k :=
    congrArg (texActualLaneStartMaterial banks launch cost base) lastEq
  have nextSeed : phaseSpliceView launch y=texActualLaneStartMaterial banks launch cost base k := by
    rw [endPose]
    rw [←startEq]
    rw [texActualLaneStartMaterial,dite_eq_left (by omega : k-1<k)]
    rfl
  have final : I k (phaseSpliceView launch y) := by rw [nextSeed]; exact charts k le_rfl
  refine ⟨clockBound k le_rfl,pos,final,?_,?_,?_,?_,?_⟩
  · intro l i hi
    have h:=final.words l i hi
    dsimp only at h
    rw [ite_eq_left l.isLt] at h
    exact h
  · intro l z lo hi
    have h:=final.cues l z lo hi
    rw [ite_eq_left l.isLt] at h
    exact h
  · change (R (texActualLaneClockMaterial cost k)).state=phaseSpliceNewMode (q*(k-1)) P ∨
      (R (texActualLaneClockMaterial cost k)).state=phaseSpliceNewMode (q*(k-1)) N
    rw [clockEq]
    exact hit
  · intro t ht
    exact early t (by rw [←clockEq]; exact ht)
  · intro t ht
    exact visits t (by rw [←clockEq]; exact ht)

end TwoTapes.Physical.Preparation
