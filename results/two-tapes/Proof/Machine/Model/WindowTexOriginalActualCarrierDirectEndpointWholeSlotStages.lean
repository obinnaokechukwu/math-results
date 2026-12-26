module
public import WindowTexActualDirectEndpointOneLaneEveryPaidPrefixMaterial
public import WindowTexActualFailedDirectSerialExtendPrefixMaterial
public import WindowTexOriginalFailedDirectSerialActualLaneRun
public import WindowTexOriginalDirectEndpointWholeOneLaneCycle
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalDirectEndpointWholeSlotActuallyStages
public import WindowTexOriginalDirectActualAViewRun
public import WindowTexOriginalFixedGuidePlaneOldRun

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Next original direct child input is physically staged lane by
lane on one fixed controller. Every lane reads its actual current
stationary head and source radius, returns to the same real Aj/D,
and preserves earlier staged lanes. No common centred source or
unpaid reposition is used. -/
theorem texActualDirectEndpointWholeSlotWithPrefixesMaterial {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (kPos : 0<k)
    (c : Configuration 6 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b))
    (Bp : Int) (s m L : Nat) (sPos : 0<s) (mPos : 0<m)
    (entry : c.state=5) (pose : c.headB=Bp+Int.ofNat s)
    (center : Fin k → Nat)
    (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (shortLo shortHi slotLo : Fin h → Bool)
    (home headerLast : Fin (TexOriginalSharedFrameB p b) → Bool)
    (loChart : ∀ i<m,shortLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (c.tapeA (c.headA+Int.ofNat i))))=decide (i=0))
    (hiChart : ∀ i<m,shortHi (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (c.tapeA (c.headA+Int.ofNat i))))=decide (i+1=m))
    (slotGuide : ∀ i<4*m+1,slotLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (c.tapeA (c.headA+Int.ofNat i))))=
      decide (i=0))
    (endpoint : ∀ i<4*m+1,texOriginalDirectEndpointBit (c.tapeA (c.headA+Int.ofNat i))=
      (if i+1=4*m+1 then (1 : Fin 2) else 0))
    (marked : ∀ j i,i≤4*L→(texSharedWindowLaneWord hp hd hh hr E (c.tapeB (c.headB+Int.ofNat i)) j).2=
      decide (i=center j))
    (protectedHome : ∀ i≤s+4*L,home (c.tapeB (Bp+Int.ofNat i))=decide (i=0))
    (realHeader : ∀ i<s,headerLast (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (ownsA ownsB writeA : Int → Prop)
    (aLease : ∀ i<4*m+1,ownsA (c.headA+Int.ofNat i) ∧ writeA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i)) :
    let n := 4*m+1
    let bill := fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let lane := fun j : Fin k=>texActualDirectSuffixThreePredicateLaneCycleTable
      (fun w=>(texSharedWindowLaneWord hp hd hh hr E w j).2)
      (fun x=>shortLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x))) (fun x=>shortHi (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
      (fun x=>slotLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
      (texOriginalDirectEndpointSelectedStageTable hp hd hh hr E j) home headerLast
    let seed := texOriginalFailedDirectSerialCfg (⟨0,kPos⟩ : Fin k) (texOriginalDirectSuffixSourceCfg c)
    let R := run (texOriginalFailedDirectSerialTable lane) seed
    let total := (List.ofFn bill).sum
    let out := R total
    (∀ t<total,(R t).state.val<11*k) ∧
    (∀ t≤total,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤total,(R t).tapeB=c.tapeB) ∧
    out.state.val=11*k ∧ out.headA=c.headA ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    (∀ j i,i<n → E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld (out.tapeA (c.headA+Int.ofNat i)))) j=
      texSharedWindowLaneWord hp hd hh hr E (c.tapeB (c.headB+Int.ofNat (center j-2*m+i))) j) ∧
    (∀ z,stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (out.tapeA z))=stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (c.tapeA z))) ∧
    (∀ z,stationaryTaggedSlotLast (texOriginalDirectEndpointOld (out.tapeA z))=stationaryTaggedSlotLast (texOriginalDirectEndpointOld (c.tapeA z))) ∧
    ∀ i<n,texOriginalDirectEndpointBit (out.tapeA (c.headA+Int.ofNat i))=(if i+1=n then 1 else 0) := by
  intro n bill lane seed R total out
  let stageClock := fun j : Nat => ((List.ofFn bill).take j).sum
  let frame := fun (j : Nat) (c : Configuration (11*k+1) (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b)) =>
    c.state.val=(if j<k then 11*j+5 else 11*k)
  have schedule (j : Fin k) :
      stageClock (j.val+1)=stageClock j.val+bill j := by
    dsimp [stageClock]
    have ht : j.val<(List.ofFn bill).length := by simp
    rw [List.take_succ_eq_append_getElem ht,List.sum_append]
    simp
  have appendix (i t : Nat) : R (i+t)=run (texOriginalFailedDirectSerialTable lane) (R i) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change step (texOriginalFailedDirectSerialTable lane) (R (i+t))=
        step (texOriginalFailedDirectSerialTable lane) (run (texOriginalFailedDirectSerialTable lane) (R i) t)
      rw [ih]
  have loop (j : Nat) (cap : j≤k) :
      let x := R (stageClock j)
      frame j x ∧ x.headA=c.headA ∧ x.headB=c.headB ∧ x.tapeB=c.tapeB ∧
      (∀ i : Fin k,i.val<j → ∀ a<n,E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld (x.tapeA (c.headA+Int.ofNat a)))) i=
        texSharedWindowLaneWord hp hd hh hr E (c.tapeB (c.headB+Int.ofNat (center i-2*m+a))) i) ∧
      (∀ z,stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (x.tapeA z))=stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (c.tapeA z))) ∧
      (∀ z,stationaryTaggedSlotLast (texOriginalDirectEndpointOld (x.tapeA z))=stationaryTaggedSlotLast (texOriginalDirectEndpointOld (c.tapeA z))) ∧
      (∀ z,texOriginalDirectEndpointBit (x.tapeA z)=texOriginalDirectEndpointBit (c.tapeA z)) ∧
      (∀ t<stageClock j,(R t).state.val<11*k) ∧
      ∀ t≤stageClock j,(R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB := by
    induction j with
    | zero =>
      have nilClock : stageClock 0=0 := rfl
      change frame 0 (R (stageClock 0)) ∧ _
      rw [nilClock]
      have m : frame 0 seed := by
        simp [frame,seed,texOriginalFailedDirectSerialCfg,texOriginalFailedDirectLaneImage,
          texOriginalDirectSuffixSourceCfg,entry,kPos]
        rfl
      have ownA0 := (aLease 0 (by omega)).1
      change ownsA (c.headA+0) at ownA0
      rw [Int.add_zero] at ownA0
      have ownB0 := bLease s (by omega)
      rw [←pose] at ownB0
      refine ⟨m,rfl,rfl,rfl,fun _ h=>False.elim (Nat.not_lt_zero _ h),fun _=>rfl,fun _=>rfl,fun _=>rfl,?_,?_⟩
      · intro t h
        omega
      · intro t cap
        have zero : t=0 := by omega
        subst t
        exact ⟨rfl,ownA0,ownB0⟩
    | succ j ih =>
      let i : Fin k := ⟨j,by omega⟩
      obtain ⟨mode,ha,hb,tb,prefixRows,held,innerLastHeld,lastHeld,priorFirst,priorFacts⟩ := ih (by omega)
      let w := R (stageClock j)
      let localSeed : Configuration 6 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b) :=
        ⟨5,w.tapeA,w.tapeB,w.headA,w.headB⟩
      have image : w=texOriginalFailedDirectSerialCfg i (texOriginalDirectSuffixSourceCfg localSeed) := by
        have scalar : w.state=(texOriginalFailedDirectSerialCfg i (texOriginalDirectSuffixSourceCfg localSeed)).state := by
          apply Fin.ext
          change w.state.val=11*j+5
          have h : j<k := i.isLt
          exact mode.trans (ite_eq_left h)
        change w=⟨(texOriginalFailedDirectSerialCfg i (texOriginalDirectSuffixSourceCfg localSeed)).state,
          w.tapeA,w.tapeB,w.headA,w.headB⟩
        rw [←scalar]
      have lPose : localSeed.headB=Bp+Int.ofNat s := hb.trans pose
      have lGuide (a : Nat) (h : a<m) :
          shortLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (localSeed.tapeA (localSeed.headA+Int.ofNat a))))=decide (a=0) := by
        change shortLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (w.tapeA (w.headA+Int.ofNat a))))=_
        rw [show w.headA=c.headA from ha,held]
        exact loChart a h
      have hGuide (a : Nat) (h : a<m) :
          shortHi (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (localSeed.tapeA (localSeed.headA+Int.ofNat a))))=decide (a+1=m) := by
        change shortHi (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (w.tapeA (w.headA+Int.ofNat a))))=_
        rw [show w.headA=c.headA from ha,held]
        exact hiChart a h
      have sGuide (a : Nat) (h : a<n) :
          slotLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (localSeed.tapeA (localSeed.headA+Int.ofNat a))))=decide (a=0) := by
        change slotLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (w.tapeA (w.headA+Int.ofNat a))))=_
        rw [show w.headA=c.headA from ha,held]
        exact slotGuide a h
      have ep (a : Nat) (h : a<n) : texOriginalDirectEndpointBit (localSeed.tapeA (localSeed.headA+Int.ofNat a))=
          (if a+1=n then 1 else 0) := by
        change texOriginalDirectEndpointBit (w.tapeA (w.headA+Int.ofNat a))=_
        rw [show w.headA=c.headA from ha,lastHeld]
        exact endpoint a h
      have mChart (a : Nat) (h : a≤4*L) :
          (texSharedWindowLaneWord hp hd hh hr E (localSeed.tapeB (localSeed.headB+Int.ofNat a)) i).2=
          decide (a=center i) := by
        change (texSharedWindowLaneWord hp hd hh hr E (w.tapeB (w.headB+Int.ofNat a)) i).2=_
        rw [show w.headB=c.headB from hb,show w.tapeB=c.tapeB from tb]
        exact marked i a h
      have homeChart (a : Nat) (h : a≤s+4*L) : home (localSeed.tapeB (Bp+Int.ofNat a))=decide (a=0) := by
        change home (w.tapeB (Bp+Int.ofNat a))=_
        rw [show w.tapeB=c.tapeB from tb]
        exact protectedHome a h
      have hdr (a : Nat) (h : a<s) : headerLast (localSeed.tapeB (Bp+Int.ofNat a))=decide (a+1=s) := by
        change headerLast (w.tapeB (Bp+Int.ofNat a))=_
        rw [show w.tapeB=c.tapeB from tb]
        exact realHeader a h
      have al (a : Nat) (h : a<n) :
          ownsA (localSeed.headA+Int.ofNat a) ∧ writeA (localSeed.headA+Int.ofNat a) := by
        change ownsA (w.headA+Int.ofNat a) ∧ writeA (w.headA+Int.ofNat a)
        rw [show w.headA=c.headA from ha]
        exact aLease a h
      obtain ⟨early,finished,endA,endB,raw,readback,other,protectedRows,innerLast,keepTags⟩ :=
        texOriginalDirectEndpointWholeOneLaneCycle hp hd hh hr E i localSeed Bp s m L (center i)
          sPos mPos rfl lPose (left i) (right i)
          (fun w=>shortLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld w)))
          (fun w=>shortHi (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld w)))
          slotLo home headerLast lGuide hGuide sGuide ep mChart homeChart hdr ownsA ownsB writeA al bLease
      have laneFacts:=texActualDirectEndpointOneLaneEveryPaidPrefixMaterial hp hd hh hr E i localSeed Bp s m L (center i)
          sPos mPos rfl lPose (left i) (right i)
          (fun w=>shortLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld w)))
          (fun w=>shortHi (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld w)))
          slotLo home headerLast lGuide hGuide sGuide ep mChart homeChart hdr ownsA ownsB writeA al bLease
      have sourceImage : R (stageClock j)=texOriginalFailedDirectSerialCfg i (texOriginalDirectSuffixSourceCfg localSeed) := image
      have beforeB : (texOriginalDirectSuffixSourceCfg localSeed).tapeB=c.tapeB := tb
      obtain ⟨newFirst,newFacts⟩ := texActualFailedDirectSerialExtendPrefixMaterial lane seed i
        (texOriginalDirectSuffixSourceCfg localSeed) (stageClock j) (bill i) ownsA ownsB c.tapeB
        sourceImage priorFirst priorFacts beforeB early laneFacts
      have nextClock : stageClock (j+1)=stageClock j+bill i := schedule i
      have firstNew : ∀ t<stageClock (j+1),(R t).state.val<11*k := by
        rw [nextClock]
        exact newFirst
      have factsNew : ∀ t≤stageClock (j+1),(R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB := by
        rw [nextClock]
        exact newFacts
      let y := run (lane i) (texOriginalDirectSuffixSourceCfg localSeed) (bill i)
      have runY : R (stageClock (j+1))=texOriginalFailedDirectSerialCfg i y := by
        rw [show stageClock (j+1)=stageClock j+bill i from schedule i,appendix]
        rw [show R (stageClock j)=texOriginalFailedDirectSerialCfg i (texOriginalDirectSuffixSourceCfg localSeed) from image]
        exact texOriginalFailedDirectSerialActualLaneRun lane i (texOriginalDirectSuffixSourceCfg localSeed)
          (bill i) early (bill i) (Nat.le_refl _)
      rw [runY]
      refine ⟨?_,endA.trans ha,endB.trans hb,raw.trans tb,?_,?_,?_,?_,firstNew,factsNew⟩
      · change (texOriginalFailedDirectLaneImage i y.state).val=_
        rw [show y.state=10 from Fin.ext finished]
        unfold texOriginalFailedDirectLaneImage
        rw [ite_eq_left (show (10 : Fin 11).val=10 from rfl)]
        by_cases more : j+1<k
        · have h : i.val+1<k := more
          rw [dite_eq_left h,ite_eq_left more]
        · have h : ¬ i.val+1<k := more
          rw [dite_eq_right h,ite_eq_right more]
          rfl
      · intro l hl a ahi
        by_cases equal : l=i
        · subst l
          have val := readback a ahi
          change E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld
            (y.tapeA (localSeed.headA+Int.ofNat a)))) i=_ at val
          rw [show localSeed.headA=c.headA from ha] at val
          change E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld
            (y.tapeA (c.headA+Int.ofNat a)))) i=_
          exact val.trans (congrArg (fun w=>texSharedWindowLaneWord hp hd hh hr E w i)
            (by rw [show localSeed.tapeB=c.tapeB from tb,show localSeed.headB=c.headB from hb]))
        · have earlier : l.val<j := by
            have no : l.val≠j := fun eq=>equal (Fin.ext eq)
            omega
          exact (other l equal _).trans (prefixRows l earlier a ahi)
      · intro z0
        exact (protectedRows z0).trans (held z0)
      · intro z0
        exact (innerLast z0).trans (innerLastHeld z0)
      · intro z0
        exact (keepTags z0).trans (lastHeld z0)
  have all := loop k (Nat.le_refl _)
  have doneClock : stageClock k=total := by
    dsimp [stageClock,total]
    exact congrArg List.sum (List.take_of_length_le (by simp))
  rw [doneClock] at all
  obtain ⟨mode,ha,hb,tb,data,kept,innerLast,tags,first,facts⟩ := all
  exact ⟨first,(fun t cap=>(facts t cap).2),(fun t cap=>(facts t cap).1),
    mode.trans (ite_eq_right (Nat.lt_irrefl _)),ha,hb,tb,
    (fun j i hi=>data j j.isLt i hi),kept,innerLast,fun i hi=>(tags _).trans (endpoint i hi)⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Next original direct child input is physically staged lane by
lane on one fixed controller. Every lane reads its actual current
stationary head and source radius, returns to the same real Aj/D,
and preserves earlier staged lanes. No common centred source or
unpaid reposition is used. -/
theorem texOriginalActualCarrierDirectEndpointWholeSlotStages {p b h k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (kPos : 0<k)
    (gr : 0<r) (c : Configuration 6 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (Bp : Int) (s m L : Nat) (sPos : 0<s) (mPos : 0<m)
    (entry : c.state=5) (pose : c.headB=Bp+Int.ofNat s)
    (center : Fin k → Nat)
    (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (shortLo shortHi slotLo : Fin (2*TexChildHeaderAlphabet h) → Bool)
    (home headerLast : Fin (TexOriginalSharedFrameB p b) → Bool)
    (loChart : ∀ i<m,shortLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp (c.tapeA (c.headA+Int.ofNat i)))))=decide (i=0))
    (hiChart : ∀ i<m,shortHi (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp (c.tapeA (c.headA+Int.ofNat i)))))=decide (i+1=m))
    (slotGuide : ∀ i<4*m+1,slotLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp (c.tapeA (c.headA+Int.ofNat i)))))=
      decide (i=0))
    (endpoint : ∀ i<4*m+1,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i+1=4*m+1 then (1 : Fin 2) else 0))
    (marked : ∀ j i,i≤4*L → (texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (c.tapeB (c.headB+Int.ofNat i))) j).2=
      decide (i=center j))
    (protectedHome : ∀ i≤s+4*L,home (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i)))=decide (i=0))
    (realHeader : ∀ i<s,headerLast (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i)))=decide (i+1=s))
    (ownsA ownsB writeA : Int → Prop)
    (aLease : ∀ i<4*m+1,ownsA (c.headA+Int.ofNat i) ∧ writeA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i)) :
    let view := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let n := 4*m+1
    let bill := fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let lane := fun j : Fin k=>texActualDirectSuffixThreePredicateLaneCycleTable
      (fun w=>(texSharedWindowLaneWord hp hd hh hr E w j).2)
      (fun x=>shortLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
      (fun x=>shortHi (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
      (fun x=>slotLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
      (texOriginalDirectEndpointSelectedStageTable hp hd hh hr E j) home headerLast
    let seed := texOriginalFailedDirectSerialCfg (⟨0,kPos⟩ : Fin k) (texOriginalDirectSuffixSourceCfg c)
    let bank := texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable view (texOriginalFailedDirectSerialTable lane))
    let R := run bank seed
    let total := (List.ofFn bill).sum
    let out := R total
    (∀ t<total,(R t).state.val<11*k) ∧
    (∀ t≤total,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤total,(R t).tapeB=c.tapeB) ∧
    out.state.val=11*k ∧ out.headA=c.headA ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    (∀ j i,i<n → E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld (view (out.tapeA (c.headA+Int.ofNat i))))) j=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (c.tapeB (c.headB+Int.ofNat (center j-2*m+i)))) j) ∧
    (∀ z,stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (view (out.tapeA z)))=
      stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (view (c.tapeA z)))) ∧
    (∀ z,stationaryTaggedSlotLast (texOriginalDirectEndpointOld (view (out.tapeA z)))=
      stationaryTaggedSlotLast (texOriginalDirectEndpointOld (view (c.tapeA z)))) ∧
    ∀ i<n,stationarySlotPayload (by decide : 0<2) (out.tapeA (c.headA+Int.ofNat i))=(if i+1=n then 1 else 0) := by
  intro view n bill lane seed bank R total out
  let rawCfg := texOriginalFixedGuidePlaneOldProject gr c
  let x := texOriginalDirectAViewConfiguration view rawCfg
  let rawSeed := texOriginalFailedDirectSerialCfg (⟨0,kPos⟩ : Fin k) (texOriginalDirectSuffixSourceCfg x)
  let Q := run (texOriginalFailedDirectSerialTable lane) rawSeed
  have endChart (i : Nat) (hi : i<n) :
      texOriginalDirectEndpointBit (x.tapeA (x.headA+Int.ofNat i))=(if i+1=n then 1 else 0) :=
    (texOriginalDirectActualAFieldOrderEndpoint hp (c.tapeA (c.headA+Int.ofNat i))).trans (endpoint i hi)
  obtain ⟨first,visits,allB,st,ha,hb,held,copied,old,oldLast,marks⟩ :=
    texActualDirectEndpointWholeSlotWithPrefixesMaterial hp hd hh hr E kPos x Bp s m L sPos mPos entry pose center
      left right shortLo shortHi slotLo home headerLast loChart hiChart slotGuide endChart marked protectedHome
      realHeader ownsA ownsB writeA aLease bLease
  have same (t : Nat) : texOriginalDirectAViewConfiguration view (texOriginalFixedGuidePlaneOldProject gr (R t))=Q t :=
    (congrArg (texOriginalDirectAViewConfiguration view)
      (texOriginalFixedGuidePlaneOldRun gr (texOriginalDirectAViewTable view (texOriginalFailedDirectSerialTable lane)) seed t).1).trans
      (texOriginalDirectAViewRun view (texOriginalFailedDirectSerialTable lane)
        (texOriginalFixedGuidePlaneOldProject gr seed) t)
  have rawA (t : Nat) (z : Int) : view ((R t).tapeA z)=(Q t).tapeA z :=
    congrArg (fun w=>w.tapeA z) (same t)
  have rawB (t : Nat) (z : Int) : stationarySlotOld gr ((R t).tapeB z)=(Q t).tapeB z :=
    congrArg (fun w=>w.tapeB z) (same t)
  have allHeld (t : Nat) (ht : t≤total) : (R t).tapeB=c.tapeB := by
    funext z
    apply (texEpochActualSlotSplit gr).injective
    apply Prod.ext
    · exact (rawB t z).trans (congrFun (allB t ht) z)
    · exact (texOriginalFixedGuidePlaneOldRun gr (texOriginalDirectAViewTable view (texOriginalFailedDirectSerialTable lane)) seed t).2 z
  refine ⟨?_,?_,allHeld,?_,?_,?_,allHeld total le_rfl,?_,?_,?_,?_⟩
  · intro t ht
    exact (congrArg (fun x=>x.state.val) (same t)).trans_lt (first t ht)
  · intro t ht
    rw [show (R t).headA=(Q t).headA from congrArg Configuration.headA (same t),
        show (R t).headB=(Q t).headB from congrArg Configuration.headB (same t)]
    exact visits t ht
  · exact (congrArg (fun x=>x.state.val) (same total)).trans st
  · exact (congrArg Configuration.headA (same total)).trans ha
  · exact (congrArg Configuration.headB (same total)).trans hb
  · intro j i hi
    rw [rawA]
    exact copied j i hi
  · intro z
    rw [rawA]
    exact old z
  · intro z
    rw [rawA]
    exact oldLast z
  · intro i hi
    rw [←texOriginalDirectActualAFieldOrderEndpoint hp (out.tapeA (c.headA+Int.ofNat i)),rawA]
    exact marks i hi

end TwoTapes.Physical.Preparation
