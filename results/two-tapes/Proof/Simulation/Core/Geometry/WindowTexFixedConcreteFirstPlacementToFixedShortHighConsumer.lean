module
public import WindowTexFixedConcretePostPlacementDepositConsumer
public import WindowUnarySignedRulerDrive
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Newly derived conditional post-placement consumer. Starting from the
genuinely placed configuration of the old physical table, pay m actual
B-deposit ticks and m actual A-only rewind ticks on the same run.
The explicit B origin relation comes from the revised placed B0 and Bc;
this is not a claim about the unavailable historical atLow interface. -/
theorem texFixedConcreteFirstPlacementToFixedShortHighConsumer {q a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (old : Table q (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (c : Configuration q (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (gate : Fin q) (cut m : Nat) (Bc : Int) (positive : 0<m)
    (hit : (run old c cut).state=gate)
    (earlier : ∀ t<cut,(run old c t).state≠gate)
    (ownsA ownsB scratchB : Int→Prop) :
    let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
    let shortLoA := fun w=>rulerLowBit (unitRulerBits (P.readA w))
    let y := run old c cut
    y.headB+Int.ofNat (m+1)=Bc →
    (∀ i<m,let w:=P.readA (y.tapeA (y.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m)) →
    (∀ i<m,ownsA (y.headA+Int.ofNat i)) →
    (∀ i<m,ownsB (y.headB+Int.ofNat i) ∧ scratchB (y.headB+Int.ofNat i)) →
    let dep := texFixedSecondLiftBank P
      (rulerSingleCopyTable (packedRulerDouble a (UnitRulerB b) ha0 (consumedInnerPositive b hb0)))
    let J := phaseSpliceTable old dep gate (0 : Fin 2)
    let mid := run J (phaseSpliceOldCfg 2 c)
    let rewind := signedRulerDriveTable (b:=TexFixedSecondFullB p b) shortLoA .left .stay false
    let T := phaseSpliceTable J rewind (phaseSpliceNewMode q (1 : Fin 2)) (0 : Fin 2)
    let R := run T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    let stop := phaseSpliceNewMode (q+2) (1 : Fin 2)
    (∀ t≤cut+m,R t=phaseSpliceOldCfg 2 (mid t)) ∧
    (∀ t<cut+m+m,(R t).state≠stop) ∧
    R (cut+m+m)=⟨stop,y.tapeA,(mid (cut+m)).tapeB,y.headA,Bc-2⟩ ∧
    (mid (cut+m)).tapeB (Bc-1)=y.tapeB (Bc-1) ∧
    (mid (cut+m)).tapeB Bc=y.tapeB Bc ∧
    (∀ i<m,unitRulerBits (P.readB ((mid (cut+m)).tapeB (y.headB+Int.ofNat i)))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m))) ∧
    (∀ i≤m,ownsA (R (cut+i)).headA ∧ ownsB (R (cut+i)).headB ∧
      (R (cut+i)).tapeB (Bc-1)=y.tapeB (Bc-1) ∧ (R (cut+i)).tapeB Bc=y.tapeB Bc) ∧
    (∀ i≤m,ownsA (R (cut+m+i)).headA ∧ ownsB (R (cut+m+i)).headB) := by
  intro P loA y headRel chart ownA ownB dep J mid rewind T R stop
  obtain ⟨firstDep,hitDep,headDepA,headDepB,ink,depVisits⟩ :=
    texFixedConcretePostPlacementDepositConsumer ha0 hb0 ha hb hA hr hp hB hbody hret
      old c gate cut m Bc positive hit earlier ownsA ownsB scratchB headRel chart ownA ownB
  let d := mid (cut+m)
  let start := phaseSpliceView (0 : Fin 2) d
  let U := run rewind start
  obtain ⟨ownAEnd,ownBEnd,heldA,keepReturn,keepChild⟩ := depVisits m (Nat.le_refl m)
  have backAddr (i : Nat) (hi : i<m) :
      signedRulerAddress start.headA .left i=y.headA+Int.ofNat (m-1-i) := by
    change signedRulerAddress d.headA .left i=y.headA+Int.ofNat (m-1-i)
    have reachedA : d.headA=y.headA+Int.ofNat (m-1) := headDepA
    rw [reachedA]
    simp only [signedRulerAddress,Motion.delta,Int.ofNat_eq_natCast]
    omega
  have guide (i : Nat) (hi : i<m) :
      loA (start.tapeA (signedRulerAddress start.headA .left i))=decide (i+1=m) := by
    rw [backAddr i hi]
    change loA (d.tapeA (y.headA+Int.ofNat (m-1-i)))=_
    rw [heldA]
    have low := (chart (m-1-i) (by omega)).1
    change loA (y.tapeA (y.headA+Int.ofNat (m-1-i)))=decide (m-1-i=0) at low
    rw [low]
    by_cases last : i+1=m
    · have zero : m-1-i=0 := by omega
      simp [zero,last]
    · have nonzero : m-1-i≠0 := by omega
      simp [nonzero,last]
  have leaseA (i : Nat) (hi : i<m) :
      ownsA (signedRulerAddress start.headA .left i) := by
    rw [backAddr i hi]
    exact ownA (m-1-i) (by omega)
  have leaseB (i : Nat) (_hi : i≤m-1) :
      ownsB (signedRulerAddress start.headB .stay i) := by
    change ownsB (signedRulerAddress d.headB .stay i)
    simpa only [signedRulerAddress,Motion.delta,zero_mul,add_zero] using ownBEnd
  obtain ⟨rewEarlier,rewLand,rewLeases⟩ :=
    signedRulerDriveRun loA .left .stay false start m positive rfl guide ownsA ownsB leaseA leaseB
  have backFinal : signedRulerAddress d.headA .left (m-1)=y.headA := by
    have h := backAddr (m-1) (by omega)
    change signedRulerAddress d.headA .left (m-1)=y.headA+Int.ofNat (m-1-(m-1)) at h
    rw [Nat.sub_self] at h
    change signedRulerAddress d.headA .left (m-1)=y.headA+0 at h
    simpa only [Int.add_zero] using h
  have parkedFinal : signedRulerAddress d.headB .stay (m-1)=Bc-2 := by
    simp only [signedRulerAddress,Motion.delta,zero_mul,add_zero]
    exact headDepB
  have land : U m=⟨1,y.tapeA,d.tapeB,y.headA,Bc-2⟩ := by
    have h : U m=⟨1,d.tapeA,d.tapeB,signedRulerAddress d.headA .left (m-1),
      signedRulerAddress d.headB .stay (m-1)⟩ := rewLand
    rw [heldA,backFinal,parkedFinal] at h
    exact h
  have splice := runPhaseSpliceAtFirst J rewind (phaseSpliceNewMode q (1 : Fin 2))
    (0 : Fin 2) (phaseSpliceOldCfg 2 c) (cut+m) hitDep firstDep
  have heldMid (t : Nat) (ht : t≤cut+m) : R t=phaseSpliceOldCfg 2 (mid t) :=
    splice.1 t ht
  have suffix (i : Nat) :
      R (cut+m+(i+1))=phaseSpliceNewCfg (q+2) (U (i+1)) := splice.2 i
  have paid : R (cut+m+m)=phaseSpliceNewCfg (q+2) (U m) := by
    have h := suffix (m-1)
    rw [show m-1+1=m by omega] at h
    exact h
  have earlyFinal (t : Nat) (ht : t<cut+m+m) : (R t).state≠stop := by
    intro bad
    by_cases le : t≤cut+m
    · rw [heldMid t le] at bad
      have vals := congrArg (fun k : Fin (q+2+2)=>k.val) bad
      have bound := (mid t).state.isLt
      change (mid t).state.val=q+2+1 at vals
      omega
    · let i := t-(cut+m)-1
      have date : cut+m+(i+1)=t := by dsimp [i]; omega
      have before : i+1<m := by omega
      rw [←date,suffix i] at bad
      have vals := congrArg (fun k : Fin (q+2+2)=>k.val) bad
      change q+2+(U (i+1)).state.val=q+2+1 at vals
      have st : (U (i+1)).state=(0 : Fin 2) :=
        congrArg (fun v : Configuration 2 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b)=>v.state)
          (rewEarlier (i+1) before)
      have val0 := congrArg (fun k : Fin 2=>k.val) st
      change (U (i+1)).state.val=0 at val0
      omega
  have finalEq : R (cut+m+m)=⟨stop,y.tapeA,d.tapeB,y.headA,Bc-2⟩ :=
    paid.trans (congrArg (phaseSpliceNewCfg (q+2)) land)
  refine ⟨heldMid,earlyFinal,finalEq,keepReturn,keepChild,ink,?_,?_⟩
  · intro i hi
    rw [heldMid (cut+i) (by omega)]
    obtain ⟨aOwn,bOwn,_,ret,child⟩ := depVisits i hi
    exact ⟨aOwn,bOwn,ret,child⟩
  · intro i hi
    cases i with
    | zero =>
      change ownsA (R (cut+m)).headA ∧ ownsB (R (cut+m)).headB
      have atStart : R (cut+m)=phaseSpliceOldCfg 2 d := heldMid (cut+m) (Nat.le_refl _)
      rw [atStart]
      exact ⟨ownAEnd,ownBEnd⟩
    | succ j =>
      rw [suffix j]
      exact rewLeases (j+1) hi

end TwoTapes.Physical.Preparation
