module
public import WindowTexOriginalWindowCopybackActualLaneFields
public import WindowTexActualSuccessShiftMirrorRawControlMaterial
public import WindowTexOriginalDirectSuffixCycleNoEarlyLaneExit
public import WindowTexOriginalSelectedStationaryWritePreservesActualOldBody
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Measured stationary output preserves the full independent raw control at every
actual write prefix, even where the newly returned record differs. -/
theorem texActualSelectedStationaryWritePreservesRawControlMaterial
    {p b h k g : Nat} (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (lane : Fin k)
    (n : Nat) (pos : 0<n)
    (c : Configuration 2 (2*(p*h)) (TexOriginalSharedFrameB p b)) (start : c.state=0)
    (source : ∀ i<n,stationaryTaggedSlotLast (c.tapeA (c.headA+Int.ofNat i))=
      (if i+1=n then (1 : Fin 2) else 0))
    (ownsA ownsB writesB : Int → Prop)
    (leaseA : ∀ i<n,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<n,ownsB (signedRulerAddress c.headB .right i) ∧ writesB (signedRulerAddress c.headB .right i)) :
    let T := texOriginalSharedRetainedWriteTable hp hd hh hr E lane .right
    let old := texEpochMirrorRawControl hp hd hh hr
    ∀ t≤n,∀ z,old ((run T c t).tapeB z)=old (c.tapeB z) := by
  intro T old t ht z
  classical
  obtain ⟨_,_,_,_,_,_,written,outside⟩ := texOriginalSharedRetainedWriteMeasured hp hd hh hr E lane
    .right (by decide) n pos c start source ownsA ownsB writesB leaseA leaseB t ht
  by_cases h : ∃ i<t,z=signedRulerAddress c.headB .right i
  · obtain ⟨i,hi,rfl⟩ := h
    let y := c.tapeB (signedRulerAddress c.headB .right i)
    let raw := unitRulerOld hd (unitRulerOld hh (unitRulerOld hr y))
    let w := E (stationaryTaggedSlotData hp (c.tapeA (c.headA+Int.ofNat i))) lane
    let dst := texOriginalWriteRetainedTrack E lane w (stationaryTaggedSlotData hp raw)
    have word : (run T c t).tapeB (signedRulerAddress c.headB .right i)=
        texOriginalSharedRecordPut hp hd hh hr y dst (stationaryTaggedSlotLast raw) :=
      written i hi
    unfold old
    rw [word]
    exact texEpochMirrorRawControlPutHeld hp hd hh hr y dst
  · rw [outside z (fun i hi hz=>h ⟨i,hi,hz⟩)]

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One fully measured failed-direct staging lane, from true
Aj/D to the current actual restored mark and back to Aj/D.
Copy reads its own actual stationary radius, writes only its own
A lane, and physically returns through the parent Bp header chart. -/
theorem texActualDirectSuffixOneLaneWriterRawControlMaterial
    {p b h k g : Nat} (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (lane : Fin k)
    (c : Configuration 6 (2*(p*h)) (TexOriginalSharedFrameB p b))
    (Bp : Int) (s m L center : Nat) (sPos : 0<s) (mPos : 0<m)
    (entry : c.state=5) (pose : c.headB=Bp+Int.ofNat s)
    (left : 2*m≤center) (right : center+2*m≤4*L)
    (shortLo shortHi : Fin (2*(p*h)) → Bool) (slotLo : Fin h → Bool)
    (oldHome : Fin (UnitRulerB b) → Bool) (headerLast : Fin (TexOriginalSharedFrameB p b) → Bool)
    (loChart : ∀ i<m,shortLo (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (hiChart : ∀ i<m,shortHi (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=m))
    (slotGuide : ∀ i<4*m+1,slotLo (stationaryTaggedSlotOld hp (c.tapeA (c.headA+Int.ofNat i)))=
      decide (i=0))
    (endpoint : ∀ i<4*m+1,stationaryTaggedSlotLast (c.tapeA (c.headA+Int.ofNat i))=
      (if i+1=4*m+1 then (1 : Fin 2) else 0))
    (marked : ∀ i≤4*L,(texSharedWindowLaneWord hp hd hh hr E (c.tapeB (c.headB+Int.ofNat i)) lane).2=
      decide (i=center))
    (protectedHome : ∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (c.tapeB (Bp+Int.ofNat i))))))=decide (i=0))
    (realHeader : ∀ i<s,headerLast (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (ownsA ownsB writeA : Int → Prop)
    (writeStationary : ∀ i<4*m+1,writeA (c.headB+Int.ofNat (center-2*m+i)))
    (aLease : ∀ i<4*m+1,ownsA (c.headA+Int.ofNat i) ∧ writeA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i)) :
    let mark := fun w=>(texSharedWindowLaneWord hp hd hh hr E w lane).2
    let low := fun x=>slotLo (stationaryTaggedSlotOld hp x)
    let home := fun w : Fin (TexOriginalSharedFrameB p b) =>
      oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))))
    let copy := texOriginalSharedRetainedWriteTable (h:=h) hp hd hh hr E lane .right
    let T := texActualDirectSuffixThreePredicateLaneCycleTable mark shortLo shortHi low copy home headerLast
    let n := 4*m+1
    let seek := s+center+2*m+1
    let paid := center+1+4*m+n+n+(seek+s)
    let y := run T (texOriginalDirectSuffixSourceCfg c) paid
    ∀ z,texEpochMirrorRawControl hp hd hh hr (y.tapeB z)=texEpochMirrorRawControl hp hd hh hr (c.tapeB z) := by
  intro mark low home copy T n seek paid y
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
  let d : Configuration 2 (2*(p*h)) (TexOriginalSharedFrameB p b) :=
    ⟨0,src.tapeA,src.tapeB,src.headA,src.headB⟩
  have da : d.headA=c.headA := congrArg Configuration.headA srcFields
  have db : d.headB=c.headB+Int.ofNat (center-2*m) := congrArg Configuration.headB srcFields
  have dta : d.tapeA=c.tapeA := congrArg Configuration.tapeA srcFields
  have dtb : d.tapeB=c.tapeB := congrArg Configuration.tapeB srcFields
  have nPos : 0<n := by dsimp [n]; omega
  have endChart (i : Nat) (h : i<n) : stationaryTaggedSlotLast (d.tapeA (d.headA+Int.ofNat i))=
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
  have aRight (i : Nat) (h : i<n) : ownsA (d.headA+Int.ofNat i) := (aGranted i h).1
  have bRight (i : Nat) :
      signedRulerAddress d.headB .right i=c.headB+Int.ofNat (center-2*m+i) := by
    change d.headB+1*Int.ofNat i=_
    rw [Int.one_mul,db]
    change c.headB+((center-2*m:Nat):Int)+(i:Int)=c.headB+((center-2*m+i:Nat):Int)
    exact (Int.add_assoc _ _ _).trans
      (congrArg (fun z : Int=>c.headB+z) (Int.natCast_add (center-2*m) i).symm)
  have bWritten (i : Nat) (h : i<n) : ownsB (signedRulerAddress d.headB .right i) ∧
      writeA (signedRulerAddress d.headB .right i) := by
    rw [bRight]
    exact ⟨ownStationary _ (by dsimp [n] at h; omega),writeStationary i h⟩
  have stage (t : Nat) (ht : t≤n) := texOriginalSharedRetainedWriteMeasured hp hd hh hr E
    lane .right (by decide) n nPos d rfl endChart ownsA ownsB writeA aRight bWritten t ht
  let q := run copy d n
  have copyEarly (t : Nat) (ht : t<n) : (run copy d t).state=0 :=
    (stage t (Nat.le_of_lt ht)).1.trans (ite_eq_right (Nat.ne_of_lt ht))
  have copyDone : q.state=1 := (stage n (Nat.le_refl _)).1.trans (ite_eq_left rfl)
  have endIdx : min n (n-1)=4*m := by dsimp [n]; omega
  obtain ⟨_,qa,qb,qAwhole,_,qOwn,_,_⟩ := stage n (Nat.le_refl _)
  have qA : q.headA=c.headA+Int.ofNat (4*m) := qa.trans (by rw [da,endIdx])
  have qBH : q.headB=Bp+Int.ofNat (s+center+2*m) := by
    refine qb.trans ?_
    rw [endIdx,bRight,pose]
    have e0 : s+(center-2*m+4*m)=s+center+2*m := by omega
    change Bp+(s:Int)+((center-2*m+4*m:Nat):Int)=Bp+((s+center+2*m:Nat):Int)
    exact ((Int.add_assoc _ _ _).trans (congrArg (fun z : Int=>Bp+z) (Int.natCast_add s (center-2*m+4*m)).symm)).trans (congrArg (fun z : Nat=>Bp+Int.ofNat z) e0)
  obtain ⟨_,_,outsideLane⟩ := texOriginalWindowCopybackActualLaneFields hp hd hh hr E lane
    n nPos d rfl endChart ownsA ownsB writeA aRight bWritten
  have rawControl:=texActualSelectedStationaryWritePreservesRawControlMaterial hp hd hh hr E lane
    n nPos d rfl endChart ownsA ownsB writeA aRight bWritten n (Nat.le_refl _)
  have heldControl (z:Int):texEpochMirrorRawControl hp hd hh hr (q.tapeB z)=
      texEpochMirrorRawControl hp hd hh hr (c.tapeB z) :=
    (rawControl z).trans (congrArg (texEpochMirrorRawControl hp hd hh hr) (congrFun dtb z))
  have rawPreserved := texOriginalSelectedStationaryWritePreservesActualOldBody hp hd hh hr E lane
    n nPos d rfl endChart ownsA ownsB writeA aRight bWritten n (Nat.le_refl _)
  have holdHome (t : Int) : home (q.tapeB t)=home (c.tapeB t) := by
    unfold home
    exact congrArg oldHome ((rawPreserved t).trans
      (congrArg (fun w=>stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))))
        (congrFun dtb t)))
  have oldHeader (i : Nat) (hi : i<s) : q.tapeB (Bp+Int.ofNat i)=c.tapeB (Bp+Int.ofNat i) := by
    have apart (t : Nat) (ht : t<n) : Bp+Int.ofNat i≠signedRulerAddress d.headB .right t := by
      rw [bRight,pose]
      change Bp+(i:Int)≠Bp+(s:Int)+((center-2*m+t:Nat):Int)
      omega
    exact (outsideLane _ apart).trans (congrFun dtb _)
  let a0 : Configuration 11 (2*(p*h)) (TexOriginalSharedFrameB p b) :=
    ⟨7,q.tapeA,q.tapeB,q.headA,q.headB⟩
  have reverse (i : Nat) (ht : i<n) :
      signedRulerAddress a0.headA .left i=c.headA+Int.ofNat (4*m-i) := by
    change q.headA+(-1)*Int.ofNat i=_
    rw [qA]
    change c.headA+((4*m:Nat):Int)+(-1)*(i:Int)=c.headA+((4*m-i:Nat):Int)
    have sub : ((4*m-i:Nat):Int)=((4*m:Nat):Int)-(i:Int) := Int.ofNat_sub (by dsimp [n] at ht; omega : i≤4*m)
    rw [sub]
    omega
  have rewindChart (i : Nat) (ht : i<n) :
      low (a0.tapeA (signedRulerAddress a0.headA .left i))=decide (i+1=n) := by
    rw [reverse i ht]
    change slotLo (stationaryTaggedSlotOld hp (q.tapeA (c.headA+Int.ofNat (4*m-i))))=_
    rw [show q.tapeA=c.tapeA from qAwhole.trans dta,slotGuide _ (by omega)]
    by_cases last : i+1=n
    · rw [decide_eq_true last,decide_eq_true (by dsimp [n] at last; omega : 4*m-i=0)]
    · rw [decide_eq_false last,decide_eq_false (by dsimp [n] at last; omega : 4*m-i≠0)]
  have ra (i : Nat) (ht : i<n) : ownsA (signedRulerAddress a0.headA .left i) := by
    rw [reverse i ht]
    exact (aLease _ (by omega)).1
  obtain ⟨_,rewound,_⟩ := texOriginalDirectSuffixCycleActuallyRewindsA mark shortLo shortHi low copy home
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
  have vTb : v.tapeB=q.tapeB := congrArg Configuration.tapeB rewound
  let b0 : Configuration 3 (2*(p*h)) (TexOriginalSharedFrameB p b) :=
    ⟨0,v.tapeA,v.tapeB,v.headA,v.headB⟩
  have bAt (i : Nat) (h : i<seek) :
      signedRulerAddress b0.headB .left i=Bp+Int.ofNat (s+center+2*m-i) := by
    change v.headB+(-1)*Int.ofNat i=_
    rw [vB,qBH]
    change Bp+((s+center+2*m:Nat):Int)+(-1)*(i:Int)=Bp+((s+center+2*m-i:Nat):Int)
    have sub : ((s+center+2*m-i:Nat):Int)=((s+center+2*m:Nat):Int)-(i:Int) := Int.ofNat_sub (by dsimp [seek] at h; omega : i≤s+center+2*m)
    rw [sub]
    omega
  have bTarget : signedRulerAddress b0.headB .left (seek-1)=Bp := by
    rw [bAt _ (by dsimp [seek]; omega),show s+center+2*m-(seek-1)=0 by dsimp [seek]; omega]
    change Bp+0=Bp
    exact Int.add_zero _
  have homeChart (i : Nat) (h : i<seek) : home (b0.tapeB (signedRulerAddress b0.headB .left i))=decide (i+1=seek) := by
    rw [bAt i h]
    change home (v.tapeB (Bp+Int.ofNat (s+center+2*m-i)))=_
    rw [vTb,holdHome]
    have actual : home (c.tapeB (Bp+Int.ofNat (s+center+2*m-i)))=decide (s+center+2*m-i=0) :=
      protectedHome (s+center+2*m-i) (by omega)
    rw [actual]
    by_cases endNow : i+1=seek
    · rw [decide_eq_true endNow,decide_eq_true (by dsimp [seek] at endNow; omega : s+center+2*m-i=0)]
    · rw [decide_eq_false endNow,decide_eq_false (by dsimp [seek] at endNow; omega : s+center+2*m-i≠0)]
  have bOwn (i : Nat) (h : i<seek) : ownsB (signedRulerAddress b0.headB .left i) := by
    rw [bAt i h]
    exact bLease _ (by omega)
  have hChart (i : Nat) (h : i<s) : headerLast (b0.tapeB (Bp+Int.ofNat i))=decide (i+1=s) := by
    change headerLast (v.tapeB (Bp+Int.ofNat i))=_
    rw [vTb,oldHeader i h]
    exact realHeader i h
  obtain ⟨beforeHome,homeEnd,_⟩ := texDirectSuffixActuallyReachesStationaryRecordLeft home headerLast
    b0 Bp seek s (by dsimp [seek]; omega) sPos rfl bTarget homeChart hChart ownsA ownsB
    (vA.symm ▸ own0) bOwn (fun i h=>bLease i (by omega))
  have exactY : y=texOriginalDirectSuffixHomeEmbed
      (run (texDirectSuffixStationaryInletTable home headerLast) b0 (seek+s)) :=
    texOriginalDirectSuffixCycleWholeActualRun mark shortLo shortHi low copy home headerLast
      c sp n n (seek+s) sourceEarly actualSrc copyEarly copyDone v8 beforeHome
  rw [exactY,homeEnd]
  intro z
  change texEpochMirrorRawControl hp hd hh hr (v.tapeB z)=texEpochMirrorRawControl hp hd hh hr (c.tapeB z)
  rw [vTb]
  exact heldControl z

end TwoTapes.Physical.Preparation
