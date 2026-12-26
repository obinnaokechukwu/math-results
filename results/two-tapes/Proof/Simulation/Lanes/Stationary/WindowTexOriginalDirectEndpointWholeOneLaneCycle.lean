module
public import WindowTexOriginalDirectSuffixCycleNoEarlyLaneExit
public import WindowTexOriginalDirectEndpointActualLaneFields
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One fully measured failed-direct staging lane, from true
Aj/D to the current actual restored mark and back to Aj/D.
Copy reads its own actual stationary radius, writes only its own
A lane, and physically returns through the parent Bp header chart. -/
theorem texOriginalDirectEndpointWholeOneLaneCycle
    {p b h k g : Nat} (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (lane : Fin k)
    (c : Configuration 6 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b))
    (Bp : Int) (s m L center : Nat) (sPos : 0<s) (mPos : 0<m)
    (entry : c.state=5) (pose : c.headB=Bp+Int.ofNat s)
    (left : 2*m≤center) (right : center+2*m≤4*L)
    (shortLo shortHi : Fin (TexOriginalDirectEndpointA (2*(p*h))) → Bool) (slotLo : Fin h → Bool)
    (home headerLast : Fin (TexOriginalSharedFrameB p b) → Bool)
    (loChart : ∀ i<m,shortLo (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (hiChart : ∀ i<m,shortHi (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=m))
    (slotGuide : ∀ i<4*m+1,slotLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (c.tapeA (c.headA+Int.ofNat i))))=
      decide (i=0))
    (endpoint : ∀ i<4*m+1,texOriginalDirectEndpointBit (c.tapeA (c.headA+Int.ofNat i))=
      (if i+1=4*m+1 then (1 : Fin 2) else 0))
    (marked : ∀ i≤4*L,(texSharedWindowLaneWord hp hd hh hr E (c.tapeB (c.headB+Int.ofNat i)) lane).2=
      decide (i=center))
    (protectedHome : ∀ i≤s+4*L,home (c.tapeB (Bp+Int.ofNat i))=decide (i=0))
    (realHeader : ∀ i<s,headerLast (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (ownsA ownsB writeA : Int → Prop)
    (aLease : ∀ i<4*m+1,ownsA (c.headA+Int.ofNat i) ∧ writeA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i)) :
    let mark := fun w=>(texSharedWindowLaneWord hp hd hh hr E w lane).2
    let low := fun x=>slotLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x))
    let copy := texOriginalDirectEndpointSelectedStageTable hp hd hh hr E lane
    let T := texActualDirectSuffixThreePredicateLaneCycleTable mark shortLo shortHi low copy home headerLast
    let n := 4*m+1
    let seek := s+center+2*m+1
    let paid := center+1+4*m+n+n+(seek+s)
    let y := run T (texOriginalDirectSuffixSourceCfg c) paid
    let tuple := fun z=>E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld z))
    (∀ t<paid,(run T (texOriginalDirectSuffixSourceCfg c) t).state≠10) ∧
    y.state.val=10 ∧ y.headA=c.headA ∧ y.headB=c.headB ∧ y.tapeB=c.tapeB ∧
    (∀ i<n,tuple (y.tapeA (c.headA+Int.ofNat i)) lane=
      texSharedWindowLaneWord hp hd hh hr E (c.tapeB (c.headB+Int.ofNat (center-2*m+i))) lane) ∧
    (∀ j : Fin k,j≠lane → ∀ z,tuple (y.tapeA z) j=tuple (c.tapeA z) j) ∧
    (∀ z,stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (y.tapeA z))=
      stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (c.tapeA z))) ∧
    (∀ z,stationaryTaggedSlotLast (texOriginalDirectEndpointOld (y.tapeA z))=
      stationaryTaggedSlotLast (texOriginalDirectEndpointOld (c.tapeA z))) ∧
    (∀ z,texOriginalDirectEndpointBit (y.tapeA z)=texOriginalDirectEndpointBit (c.tapeA z)) := by
  intro mark low copy T n seek paid y tuple
  let sp := center+1+4*m
  let src := run (texActualRestoredMarkSourceTable mark shortLo shortHi) c sp
  have own0 : ownsA c.headA := by
    have h := (aLease 0 (by omega)).1
    change ownsA (c.headA+0) at h
    rw [Int.add_zero] at h
    exact h
  have ownStationary (i : Nat) (ht : i≤4*L) : ownsB (c.headB+Int.ofNat i) := by
    have addr : c.headB+Int.ofNat i=Bp+Int.ofNat (s+i) := by
      rw [pose]
      change Bp+(s:Int)+(i:Int)=Bp+((s+i:Nat):Int)
      exact (Int.add_assoc _ _ _).trans (congrArg (fun z : Int=>Bp+z) (Int.natCast_add s i).symm)
    rw [addr]
    exact bLease _ (by omega)
  obtain ⟨sourceEarly,sourceEnd⟩ := texActualRestoredMarkFindsDirectSourceLeft mark shortLo shortHi c
    center m mPos entry left (fun i h=>marked i (by omega)) loChart hiChart
  have srcFields : src=
      ⟨4,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat (center-2*m)⟩ := sourceEnd
  have actualSrc : src.state=4 := congrArg Configuration.state srcFields
  let d : Configuration 2 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b) :=
    ⟨0,src.tapeA,src.tapeB,src.headA,src.headB⟩
  have da : d.headA=c.headA := congrArg Configuration.headA srcFields
  have db : d.headB=c.headB+Int.ofNat (center-2*m) := congrArg Configuration.headB srcFields
  have dta : d.tapeA=c.tapeA := congrArg Configuration.tapeA srcFields
  have dtb : d.tapeB=c.tapeB := congrArg Configuration.tapeB srcFields
  have nPos : 0<n := by dsimp [n]; omega
  have endChart (i : Nat) (h : i<n) : texOriginalDirectEndpointBit (d.tapeA (d.headA+Int.ofNat i))=
      (if i+1=n then (1 : Fin 2) else 0) := by rw [da,dta]; exact endpoint i h
  have aGranted (i : Nat) (h : i<n) : ownsA (d.headA+Int.ofNat i) ∧ writeA (d.headA+Int.ofNat i) := by
    rw [da]; exact aLease i h
  have bGranted (i : Nat) (h : i<n) : ownsB (d.headB+Int.ofNat i) := by
    have addr : d.headB+Int.ofNat i=c.headB+Int.ofNat (center-2*m+i) := by
      rw [db]
      change c.headB+((center-2*m:Nat):Int)+(i:Int)=c.headB+((center-2*m+i:Nat):Int)
      exact (Int.add_assoc _ _ _).trans
        (congrArg (fun z : Int=>c.headB+z) (Int.natCast_add (center-2*m) i).symm)
    rw [addr]
    exact ownStationary _ (by dsimp [n] at h; omega)
  have stage (t : Nat) (ht : t≤n) := texOriginalDirectEndpointSelectedStageMeasured hp hd hh hr E
    lane n nPos d rfl endChart ownsA ownsB writeA aGranted bGranted t ht
  let q := run copy d n
  have copyEarly (t : Nat) (ht : t<n) : (run copy d t).state=0 :=
    (stage t (Nat.le_of_lt ht)).1.trans (ite_eq_right (Nat.ne_of_lt ht))
  have copyDone : q.state=1 := (stage n (Nat.le_refl _)).1.trans (ite_eq_left rfl)
  have endIdx : min n (n-1)=4*m := by dsimp [n]; omega
  obtain ⟨_,qa,qb,qB,_,qOwn,_,_⟩ := stage n (Nat.le_refl _)
  have qA : q.headA=c.headA+Int.ofNat (4*m) := by
    exact qa.trans (by rw [da,endIdx])
  have qBH : q.headB=Bp+Int.ofNat (s+center+2*m) := by
    apply qb.trans
    rw [endIdx,db,pose]
    have eqNat : s+(center-2*m)+4*m=s+center+2*m := by omega
    have castEq : ((s+(center-2*m)+4*m:Nat):Int)=((s+center+2*m:Nat):Int) :=
      congrArg Int.ofNat eqNat
    have castSum : ((s+(center-2*m)+4*m:Nat):Int)=(s:Int)+((center-2*m:Nat):Int)+((4*m:Nat):Int) :=
      (Int.natCast_add (s+(center-2*m)) (4*m)).trans
        (congrArg (fun z : Int=>z+((4*m:Nat):Int)) (Int.natCast_add s (center-2*m)))
    change Bp+(s:Int)+((center-2*m:Nat):Int)+((4*m:Nat):Int)=Bp+((s+center+2*m:Nat):Int)
    omega
  obtain ⟨readLane,otherLane,oldA,lastA,endpointA⟩ := texOriginalDirectEndpointActualLaneFields hp hd hh hr E lane
    n nPos d rfl endChart ownsA ownsB writeA aGranted bGranted
  let a0 : Configuration 11 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b) :=
    ⟨7,q.tapeA,q.tapeB,q.headA,q.headB⟩
  have reverse (i : Nat) (ht : i<n) :
      signedRulerAddress a0.headA .left i=c.headA+Int.ofNat (4*m-i) := by
    change q.headA+(-1)*Int.ofNat i=_
    rw [qA]
    change c.headA+((4*m:Nat):Int)+(-1)*(i:Int)=c.headA+((4*m-i:Nat):Int)
    have sub : ((4*m-i:Nat):Int)=((4*m:Nat):Int)-(i:Int) :=
      Int.ofNat_sub (by dsimp [n] at ht; omega : i≤4*m)
    rw [sub]
    omega
  have rewindChart (i : Nat) (ht : i<n) :
      low (a0.tapeA (signedRulerAddress a0.headA .left i))=decide (i+1=n) := by
    rw [reverse i ht]
    change slotLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (q.tapeA (c.headA+Int.ofNat (4*m-i)))))=_
    rw [oldA,dta,slotGuide _ (by omega)]
    by_cases last : i+1=n
    · rw [decide_eq_true last,decide_eq_true (by dsimp [n] at last; omega : 4*m-i=0)]
    · rw [decide_eq_false last,decide_eq_false (by dsimp [n] at last; omega : 4*m-i≠0)]
  have ra (i : Nat) (ht : i<n) : ownsA (signedRulerAddress a0.headA .left i) := by
    rw [reverse i ht]
    exact (aLease _ (by omega)).1
  obtain ⟨rewindEarly,rewound,_⟩ := texOriginalDirectSuffixCycleActuallyRewindsA mark shortLo shortHi low copy home
    headerLast a0 n nPos rfl rewindChart ownsA ownsB qOwn ra
  let v := run T a0 n
  have v8 : v.state=8 := congrArg Configuration.state rewound
  have vA : v.headA=c.headA := by
    have h : v.headA=signedRulerAddress a0.headA .left (n-1) := congrArg Configuration.headA rewound
    rw [reverse _ (by omega : n-1<n),show 4*m-(n-1)=0 by dsimp [n]; omega] at h
    change v.headA=c.headA+0 at h
    rw [Int.add_zero] at h
    exact h
  have vB : v.headB=q.headB := congrArg Configuration.headB rewound
  have vTa : v.tapeA=q.tapeA := congrArg Configuration.tapeA rewound
  have vTb : v.tapeB=c.tapeB := (congrArg Configuration.tapeB rewound).trans (qB.trans dtb)
  let b0 : Configuration 3 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b) :=
    ⟨0,v.tapeA,v.tapeB,v.headA,v.headB⟩
  have bAt (i : Nat) (h : i<seek) :
      signedRulerAddress b0.headB .left i=Bp+Int.ofNat (s+center+2*m-i) := by
    change v.headB+(-1)*Int.ofNat i=_
    rw [vB,qBH]
    change Bp+((s+center+2*m:Nat):Int)+(-1)*(i:Int)=Bp+((s+center+2*m-i:Nat):Int)
    have sub : ((s+center+2*m-i:Nat):Int)=((s+center+2*m:Nat):Int)-(i:Int) :=
      Int.ofNat_sub (by dsimp [seek] at h; omega : i≤s+center+2*m)
    rw [sub]
    omega
  have bTarget : signedRulerAddress b0.headB .left (seek-1)=Bp := by
    rw [bAt _ (by dsimp [seek]; omega),show s+center+2*m-(seek-1)=0 by dsimp [seek]; omega]
    change Bp+0=Bp
    exact Int.add_zero _
  have homeChart (i : Nat) (h : i<seek) : home (b0.tapeB (signedRulerAddress b0.headB .left i))=decide (i+1=seek) := by
    rw [bAt i h]
    change home (v.tapeB (Bp+Int.ofNat (s+center+2*m-i)))=_
    rw [vTb,protectedHome _ (by omega)]
    by_cases endNow : i+1=seek
    · rw [decide_eq_true endNow,decide_eq_true (by dsimp [seek] at endNow; omega : s+center+2*m-i=0)]
    · rw [decide_eq_false endNow,decide_eq_false (by dsimp [seek] at endNow; omega : s+center+2*m-i≠0)]
  have bOwn (i : Nat) (h : i<seek) : ownsB (signedRulerAddress b0.headB .left i) := by
    rw [bAt i h]
    exact bLease _ (by omega)
  have hChart (i : Nat) (h : i<s) : headerLast (b0.tapeB (Bp+Int.ofNat i))=decide (i+1=s) := by
    change headerLast (v.tapeB (Bp+Int.ofNat i))=_
    rw [vTb]
    exact realHeader i h
  obtain ⟨beforeHome,homeEnd,_⟩ := texDirectSuffixActuallyReachesStationaryRecordLeft home headerLast
    b0 Bp seek s (by dsimp [seek]; omega) sPos rfl bTarget homeChart hChart ownsA ownsB
    (vA.symm ▸ own0) bOwn (fun i h=>bLease i (by omega))
  have exactY : y=texOriginalDirectSuffixHomeEmbed
      (run (texDirectSuffixStationaryInletTable home headerLast) b0 (seek+s)) :=
    texOriginalDirectSuffixCycleWholeActualRun mark shortLo shortHi low copy home headerLast
      c sp n n (seek+s) sourceEarly actualSrc copyEarly copyDone v8 beforeHome
  have beforeExit (i : Nat) (ht : i<paid) :
      (run T (texOriginalDirectSuffixSourceCfg c) i).state≠10 :=
    texOriginalDirectSuffixCycleNoEarlyLaneExit mark shortLo shortHi low copy home headerLast
      c sp n n (seek+s) sourceEarly actualSrc copyEarly copyDone rewindEarly v8 beforeHome i ht
  rw [exactY,homeEnd]
  refine ⟨beforeExit,rfl,vA,pose.symm,vTb,?_,?_,?_,?_,?_⟩
  · intro i ht
    change tuple (v.tapeA (c.headA+Int.ofNat i)) lane=_
    rw [vTa]
    have current := readLane i ht
    change tuple (q.tapeA (d.headA+Int.ofNat i)) lane=
      texSharedWindowLaneWord hp hd hh hr E (d.tapeB (d.headB+Int.ofNat i)) lane at current
    rw [da,dtb,db] at current
    have addr : c.headB+Int.ofNat (center-2*m)+Int.ofNat i=
        c.headB+Int.ofNat (center-2*m+i) := by
      change c.headB+((center-2*m:Nat):Int)+(i:Int)=c.headB+((center-2*m+i:Nat):Int)
      exact (Int.add_assoc _ _ _).trans
        (congrArg (fun z : Int=>c.headB+z) (Int.natCast_add (center-2*m) i).symm)
    rw [addr] at current
    exact current
  · intro j ne z
    change tuple (v.tapeA z) j=_
    rw [vTa]
    exact (otherLane j ne z).trans (congrArg (fun u=>tuple u j) (congrFun dta z))
  · intro z
    change stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (v.tapeA z))=_
    rw [vTa]
    exact (oldA z).trans (congrArg (fun x=>stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)) (congrFun dta z))
  · intro z
    change stationaryTaggedSlotLast (texOriginalDirectEndpointOld (v.tapeA z))=_
    rw [vTa]
    exact (lastA z).trans (congrArg (fun x=>stationaryTaggedSlotLast (texOriginalDirectEndpointOld x)) (congrFun dta z))

  · intro z
    change texOriginalDirectEndpointBit (v.tapeA z)=_
    rw [vTa]
    exact (endpointA z).trans (congrArg texOriginalDirectEndpointBit (congrFun dta z))

end TwoTapes.Physical.Preparation
