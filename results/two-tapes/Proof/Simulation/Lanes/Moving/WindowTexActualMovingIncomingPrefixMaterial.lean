module
public import WindowTexActualMovingFixedIncomingTablesMaterial
public import WindowTexActualMovingStageObserversMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual causal chart for the fixed logical lanes, not the
runtime sibling count. Each earlier lane has its whole increasing
child tuple physically staged and its unique physical selected
cue. Other parent raw words and the actual independent guides
survive; the later lane step reads the reached predecessor. -/
structure TexActualMovingIncomingPrefixMaterial {p a b k r g q : Nat}
    (hp : 0<p) (E : Fin p≃TexOriginalLogicalRecord k g) (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (launch : Fin q) (Aj W limit : Int) (m : Nat) (head : Fin k→Nat) (sign : Fin k→Bool)
    (v : TexActualVirtualRecordMaterial k g)
    (base : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (done : Nat)
    (x : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) : Prop where
  mode : x.state=launch
  a : x.headA=Aj
  b : x.headB=W+Int.ofNat (6*m)
  keepA : ∀ z,texEpochIncomingSlotProtected hp (x.tapeA z)=texEpochIncomingSlotProtected hp (base.tapeA z)
  rawB : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB z)
  leftB : ∀ z,texEpochRecordLeftRead hg (x.tapeB z)=texEpochRecordLeftRead hg (base.tapeB z)
  wallB : ∀ z,texEpochLaneGuideRead D hg (x.tapeB z) (Fin.last k)=texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)
  outsideB : ∀ z,z<W ∨ W+Int.ofNat (6*m)<z→x.tapeB z=base.tapeB z
  cues : ∀ j : Fin k,j.val<done→∀ z,W≤z→z≤limit→
    texEpochLaneGuideRead D hg (x.tapeB z) j.castSucc=
      decide (z=W+Int.ofNat (if sign j then head j+2*m else head j-2*m))
  staged : ∀ j : Fin k,j.val<done→∀ i≤4*m,
    texEpochIncomingSlotDatum hp E (x.tapeA (Aj+Int.ofNat i)) j=
      (v.data j (v.head j+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m))

theorem texActualMovingIncomingInitialMaterial {p a b k r g q : Nat}
    (hp : 0<p) (E : Fin p≃TexOriginalLogicalRecord k g) (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (launch : Fin q) (Aj W limit : Int) (m : Nat) (head : Fin k→Nat) (sign : Fin k→Bool) (v : TexActualVirtualRecordMaterial k g)
    (base : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (mode : base.state=launch) (a : base.headA=Aj) (b : base.headB=W+Int.ofNat (6*m)) :
    TexActualMovingIncomingPrefixMaterial hp E D hg launch Aj W limit m head sign v base 0 base :=
  ⟨mode,a,b,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _ _=>rfl,
    fun _j bad=>False.elim (Nat.not_lt_zero _ bad),fun _j bad=>False.elim (Nat.not_lt_zero _ bad)⟩

/-- Exact paid moving selected lane clock: inclusive W clear and
return, actual sign read, inverse sign/read-head, child cue and
increasing capture, then actual slot-low/W-high return. Fixed
control padding adds no paid tick. -/
def texActualMovingIncomingLaneCostMaterial (W : Int) (m h j : Nat) (reverse : Bool) : Nat :=
  let cueAddr := W+Int.ofNat (if reverse then h+2*m else h-2*m)
  let far := texActualDetectorCaptureAddress reverse cueAddr (4*m)
  ((6*m+1)+(6*m+1))+(m+m+(m+m)+(j+1)+1)+
    (j+1+(m+m+(m+m))+(6*m-h+1)+(4*m+1+(4*m+1))+
      (4*m+1+((W+Int.ofNat (6*m)-far).toNat+1)))

theorem texActualMovingIncomingLaneCostBoundMaterial (W : Int) (m h j : Nat) (reverse : Bool)
    (within : 2*m≤h ∧ h≤4*m) :
    texActualMovingIncomingLaneCostMaterial W m h j reverse≤44*m+2*j+10 := by
  let cueAddr := W+Int.ofNat (if reverse then h+2*m else h-2*m)
  let far := texActualDetectorCaptureAddress reverse cueAddr (4*m)
  have range : W≤far ∧ far≤W+Int.ofNat (6*m) := by
    cases reverse with
    | false =>
      change W≤W+((h-2*m:Nat):Int)+((4*m:Nat):Int) ∧ W+((h-2*m:Nat):Int)+((4*m:Nat):Int)≤W+((6*m:Nat):Int)
      omega
    | true =>
      change W≤W+((h+2*m:Nat):Int)-((4*m:Nat):Int) ∧ W+((h+2*m:Nat):Int)-((4*m:Nat):Int)≤W+((6*m:Nat):Int)
      omega
  have distance : (W+Int.ofNat (6*m)-far).toNat≤6*m := by
    have lr := range.1
    have ur := range.2
    change far≤W+((6*m:Nat):Int) at ur
    change (W+((6*m:Nat):Int)-far).toNat≤6*m
    omega
  change ((6*m+1)+(6*m+1))+(m+m+(m+m)+(j+1)+1)+
    (j+1+(m+m+(m+m))+(6*m-h+1)+(4*m+1+(4*m+1))+
      (4*m+1+((W+Int.ofNat (6*m)-far).toNat+1)))≤44*m+2*j+10
  omega

/-- The actual measured previous prefix supplies every current
physical short/cap/sign/window observation. The next concrete
lane first clears the stale selected W guide, physically reads
its sign and stages the increasing child columns. Earlier lanes
survive the literal selected writer. Pad maps only the control
space to common fixed terminals, with zero additional ticks. -/
theorem texActualMovingIncomingAdvanceMaterial {p a b k r g : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (Aj W limit : Int) (m : Nat) (mp : 0<m) (head : Fin k→Nat) (sign : Fin k→Bool)
    (center : Fin k→Int) (v : TexActualVirtualRecordMaterial k g)
    (base x : Configuration (texActualMovingIncomingUniformCountMaterial k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (j : Fin k)
    (chart : TexActualMovingIncomingPrefixMaterial hp E D hg
      (⟨0,by unfold texActualMovingIncomingUniformCountMaterial; omega⟩ : Fin (texActualMovingIncomingUniformCountMaterial k))
      Aj W limit m head sign v base j.val x)
    (within : ∀ l,2*m≤head l ∧ head l≤4*m)
    (headValue : ∀ l,texActualOrientedWindowColumnMaterial (center l) m (sign l) (head l)=v.head l)
    (wChart : ∀ l i,i≤6*m→texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB (W+Int.ofNat i))) l=
      (v.data l (texActualOrientedWindowColumnMaterial (center l) m (sign l) i),
       decide (texActualOrientedWindowColumnMaterial (center l) m (sign l) i=v.head l)))
    (signChart : ∀ l,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l)
    (shortChart : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (base.tapeA (Aj+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m))
    (slotChart : ∀ i≤4*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (base.tapeA (Aj+Int.ofNat i))))=decide (i=0))
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (base.tapeA (Aj+Int.ofNat i))=decide (i=4*m))
    (left : ∀ i≤6*m,texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat i))=decide (i=0))
    (wall : ∀ i≤6*m,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (outsideClean : ∀ (l : Fin k) z,W+Int.ofNat (6*m)<z→z≤limit→texEpochLaneGuideRead D hg (base.tapeB z) l.castSucc=false)
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i≤4*m,ownsA (Aj+Int.ofNat i) ∧ writesA (Aj+Int.ofNat i))
    (leaseB : ∀ l : Fin k,∀ z,W≤z→z≤W+Int.ofNat (8*m+1+l.val)→ ownsB z)
    (windowGrant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let low := fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
    let high := fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
    let slotLow := fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let T := texActualMovingIncomingPaddedLaneMaterial hp hd hh hr hg D E j low high slotLow
    let q := texActualMovingIncomingUniformCountMaterial k
    let P : Fin q := ⟨q-2,by unfold q texActualMovingIncomingUniformCountMaterial; omega⟩
    let N : Fin q := ⟨q-1,by unfold q texActualMovingIncomingUniformCountMaterial; omega⟩
    let paid := texActualMovingIncomingLaneCostMaterial W m (head j) j.val (sign j)
    0<paid ∧
      ((run T x paid).state=P ∨ (run T x paid).state=N) ∧
      (∀ t<paid,(run T x t).state≠P ∧ (run T x t).state≠N) ∧
      (∀ t≤paid,ownsA (run T x t).headA ∧ ownsB (run T x t).headB) ∧
      TexActualMovingIncomingPrefixMaterial hp E D hg
        (⟨0,by unfold texActualMovingIncomingUniformCountMaterial; omega⟩ : Fin (texActualMovingIncomingUniformCountMaterial k))
        Aj W limit m head sign v base (j.val+1)
        (phaseSpliceView (⟨0,by unfold texActualMovingIncomingUniformCountMaterial; omega⟩ : Fin (texActualMovingIncomingUniformCountMaterial k)) (run T x paid)) := by
  intro low high slotLow T q P N paid
  let c : Configuration 2 (TexActualSuccessShiftA p a) _ := phaseSpliceView 0 x
  have obs (z : Int) := texActualMovingStageObserversHeldMaterial hN hw ha hA hp
    (x.tapeA z) (base.tapeA z) (chart.keepA z)
  have shortNow (i : Nat) (hi : i<m) : let w:=c.tapeA (c.headA+Int.ofNat i)
      low w=decide (i=0) ∧ high w=decide (i+1=m) := by
    change low (x.tapeA (x.headA+Int.ofNat i))=_ ∧ high (x.tapeA (x.headA+Int.ofNat i))=_
    rw [chart.a]
    dsimp [low,high]
    rw [(obs _).1]
    exact shortChart i hi
  have slotNow (i : Nat) (hi : i≤4*m) : slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    change slotLow (x.tapeA (x.headA+Int.ofNat i))=_
    rw [chart.a]; dsimp [slotLow]; rw [(obs _).2.1]
    exact slotChart i hi
  have capNow (i : Nat) (hi : i≤4*m) : texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=4*m) := by
    change texEpochSlotOneWindowCap (x.tapeA (x.headA+Int.ofNat i))=_
    rw [chart.a,(obs _).2.2]
    exact cap i hi
  have slotFactor (u w : Fin (TexActualSuccessShiftA p a)) (held : texEpochIncomingSlotProtected hp u=texEpochIncomingSlotProtected hp w) :
      slotLow u=slotLow w := congrArg (fun z=>rulerLowBit (unitRulerBits z))
    (texActualMovingStageObserversHeldMaterial hN hw ha hA hp u w held).2.1
  have signs : texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat (8*m+1+j.val))) (Fin.last k)=sign j := by
    change texEpochLaneGuideRead D hg (x.tapeB _) (Fin.last k)=_
    rw [chart.wallB]; exact signChart j
  have wNow (i : Nat) (hi : i≤6*m) :
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) j=
      (v.data j (texActualOrientedWindowColumnMaterial (center j) m (sign j) i),
       decide (texActualOrientedWindowColumnMaterial (center j) m (sign j) i=v.head j)) := by
    change texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB _)) j=_
    rw [chart.rawB]
    exact wChart j i hi
  have outsideNow (z : Int) (lo : W+Int.ofNat (6*m)<z) (hi : z≤limit) :
      texEpochLaneGuideRead D hg (c.tapeB z) j.castSucc=false := by
    change texEpochLaneGuideRead D hg (x.tapeB z) j.castSucc=false
    rw [chart.outsideB z (Or.inr lo)]
    exact outsideClean j z lo hi
  have cueWithin : (if sign j then head j+2*m else head j-2*m)≤6*m := by
    have h:=within j
    cases sign j <;> simp <;> omega
  have cueGrant := windowGrant _ cueWithin
  obtain ⟨first,mode,headA',headB',_,datum,cue,off,other,heldLeft,heldRaw,heldA,heldOtherA,visits⟩ :=
    texActualMovingIncomingLaneMaterial hp hd hh hr hg D E j (sign j) low high slotLow slotFactor
      c rfl W (center j) m (head j) mp v (within j) chart.b signs (headValue j) wNow shortNow slotNow capNow
      (fun i hi=>(chart.wallB _).trans (wall i hi)) ownsA ownsB writesA writesB
      (fun i hi=>by
        change ownsA (x.headA+Int.ofNat i) ∧ writesA (x.headA+Int.ofNat i)
        rw [chart.a]
        exact leaseA i hi)
      (leaseB j) (fun i hi=>(chart.leftB _).trans (left i hi)) windowGrant limit outsideNow cueGrant
  let rawTable := texActualMovingIncomingLaneTableMaterial hp hd hh hr hg D E j low high slotLow
  let rawZero : Fin (texActualMovingIncomingModeCountMaterial j.val) :=
    ⟨0,by unfold texActualMovingIncomingModeCountMaterial texActualMovingIncomingSignWidthMaterial; omega⟩
  let uniformZero : Fin q := ⟨0,by dsimp [q]; unfold texActualMovingIncomingUniformCountMaterial; omega⟩
  let rawSeed : Configuration (texActualMovingIncomingModeCountMaterial j.val) (TexActualSuccessShiftA p a) _ :=
    ⟨rawZero,x.tapeA,x.tapeB,x.headA,x.headB⟩
  let ps := texActualMovingIncomingPositiveStopMaterial j.val
  let ns := texActualMovingIncomingNegativeStopMaterial j.val
  have hit : (run rawTable rawSeed paid).state=ps ∨ (run rawTable rawSeed paid).state=ns := by
    rw [show (run rawTable rawSeed paid).state=(if sign j then ns else ps) from mode]
    cases sign j <;> simp
  obtain ⟨replay,early,atStop,vis⟩ := texOriginalPadTwoMeasured (texActualMovingIncomingFitsMaterial j) ps ns
    (texActualMovingIncomingStopsDistinctMaterial j.val) rawTable rawSeed paid first hit ownsA ownsB visits
  let embed := fun z : Configuration (texActualMovingIncomingModeCountMaterial j.val) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>
    (⟨texOriginalPadTwoMode (texActualMovingIncomingFitsMaterial j) ps ns z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ :
      Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
  have p0 : rawZero≠ps := by
    intro eq; have val:=congrArg Fin.val eq
    dsimp [rawZero,ps,texActualMovingIncomingPositiveStopMaterial,phaseSpliceOldMode,phaseSpliceNewMode] at val
    omega
  have n0 : rawZero≠ns := by
    intro eq; have val:=congrArg Fin.val eq
    dsimp [rawZero,ns,texActualMovingIncomingNegativeStopMaterial,phaseSpliceNewMode] at val
    omega
  have same : embed rawSeed=x := by
    have eta : x=⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ := by cases x; rfl
    rw [eta,chart.mode]
    dsimp [embed,rawSeed]
    rw [show texOriginalPadTwoMode (texActualMovingIncomingFitsMaterial j) ps ns rawZero=uniformZero by
      unfold texOriginalPadTwoMode; rw [ite_eq_right p0,ite_eq_right n0]]
  change ∀ t≤paid,run T (embed rawSeed) t=embed (run rawTable rawSeed t) at replay
  change ∀ t<paid,(run T (embed rawSeed) t).state≠P ∧ (run T (embed rawSeed) t).state≠N at early
  change (run T (embed rawSeed) paid).state=P ∨ (run T (embed rawSeed) paid).state=N at atStop
  change ∀ t≤paid,ownsA (run T (embed rawSeed) t).headA ∧ ownsB (run T (embed rawSeed) t).headB at vis
  rw [same] at replay early atStop vis
  refine ⟨by dsimp [paid,texActualMovingIncomingLaneCostMaterial]; omega,atStop,early,vis,?_⟩
  let y := phaseSpliceView uniformZero (run T x paid)
  let result := run rawTable rawSeed paid
  have real : run T x paid=embed result := replay paid le_rfl
  have ya : y.headA=result.headA := congrArg Configuration.headA real
  have yb : y.headB=result.headB := congrArg Configuration.headB real
  have yt : y.tapeA=result.tapeA := congrArg Configuration.tapeA real
  have yu : y.tapeB=result.tapeB := congrArg Configuration.tapeB real
  refine ⟨rfl,ya.trans (headA'.trans chart.a),yb.trans headB',?_,?_,?_,?_,?_,?_,?_⟩
  · intro z; rw [yt]; exact (heldA z).trans (chart.keepA z)
  · intro z; rw [yu]; exact (heldRaw z).trans (chart.rawB z)
  · intro z; rw [yu]; exact (heldLeft z).trans (chart.leftB z)
  · intro z; rw [yu]
    have different : (Fin.last k : Fin (k+1))≠j.castSucc := by
      intro eq; have v:=congrArg Fin.val eq; have lim:=j.isLt; change k=j.val at v; omega
    exact (other z _ different).trans (chart.wallB z)
  · intro z away; rw [yu]; exact (off z away).trans (chart.outsideB z away)
  · intro l hl z lo hi
    rw [yu]
    by_cases sameLane : l=j
    · subst l; exact cue z lo hi
    · have ne : l.castSucc≠j.castSucc := fun eq=>sameLane (Fin.ext (congrArg (fun q : Fin (k+1)=>q.val) eq))
      exact (other z _ ne).trans (chart.cues l (by have neq : l.val≠j.val := fun e=>sameLane (Fin.ext e); omega) z lo hi)
  · intro l hl i hi
    rw [yt]
    by_cases sameLane : l=j
    · subst l; rw [←chart.a]; exact datum i hi
    · exact (heldOtherA l sameLane _).trans (chart.staged l (by have neq : l.val≠j.val := fun e=>sameLane (Fin.ext e); omega) i hi)

end TwoTapes.Physical.Preparation
