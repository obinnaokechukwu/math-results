module
public import WindowTexFixedSecondBankHeldPhysical
public import WindowUnaryRulerPackedCodec
public import WindowUnaryRulerSingleCopyMeasured
import Lean.Elab.Tactic.Omega
public import WindowUnarySignedRulerDrive
public import WindowTexFixedActualExpandedPlacementReachedLowMaterial
public import WindowTexFixedActualOriginalExpandedAfter146MeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Newly derived, conditional on the real placed configuration:
the literal physical B-deposit bank pays m ticks, preserving whole A
and both protected B cells. No placement table is asserted. -/
theorem texFixedConcretePostPlacementDepositConsumerWithExterior {q a b r p : Nat}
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
    let y := run old c cut
    y.headB+Int.ofNat (m+1)=Bc →
    (∀ i<m,let w:=P.readA (y.tapeA (y.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m)) →
    (∀ i<m,ownsA (y.headA+Int.ofNat i)) →
    (∀ i<m,ownsB (y.headB+Int.ofNat i) ∧ scratchB (y.headB+Int.ofNat i)) →
    let dep := texFixedSecondLiftBank P
      (rulerSingleCopyTable (packedRulerDouble a (UnitRulerB b) ha0 (consumedInnerPositive b hb0)))
    let J := phaseSpliceTable old dep gate (0 : Fin 2)
    let M := run J (phaseSpliceOldCfg 2 c)
    let out := M (cut+m)
    (∀ t<cut+m,(M t).state≠phaseSpliceNewMode q (1 : Fin 2)) ∧
    out.state=phaseSpliceNewMode q (1 : Fin 2) ∧
    out.headA=y.headA+Int.ofNat (m-1) ∧ out.headB=Bc-2 ∧
    (∀ i<m,unitRulerBits (P.readB (out.tapeB (y.headB+Int.ofNat i)))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m))) ∧
    (∀ i≤m,ownsA (M (cut+i)).headA ∧ ownsB (M (cut+i)).headB ∧
      (M (cut+i)).tapeA=y.tapeA ∧
      (M (cut+i)).tapeB (Bc-1)=y.tapeB (Bc-1) ∧
      (M (cut+i)).tapeB Bc=y.tapeB Bc) ∧
    (∀ w,(∀ i<m,w≠y.headB+Int.ofNat i) → out.tapeB w=y.tapeB w) := by
  intro P y headRel chart ownA ownB dep J M out
  let D := packedRulerDouble a (UnitRulerB b) ha0 (consumedInnerPositive b hb0)
  let raw := rulerSingleCopyTable D
  let z := phaseSpliceView (0 : Fin 2) y
  let cp := texFixedSecondBankProject P z
  let Q := run (texFixedSecondLiftBank P raw) z
  let S := run raw cp
  have project (t : Nat) : texFixedSecondBankProject P (Q t)=S t :=
    texFixedSecondBankProjectRun P raw z t
  have source : rulerSourceCertified D m cp :=
    ⟨fun i hi=>(chart i hi).1,fun i hi=>(chart i hi).2⟩
  obtain ⟨visits,firstRaw,doneRaw⟩ :=
    rulerSingleCopyMeasured D m cp positive rfl source ownsA ownsB scratchB ownA ownB
  have rawHeldA (w : Int) (t : Nat) (ht : t≤m) : (S t).tapeA w=(S 0).tapeA w :=
    congrFun (visits t ht).1.heldA w
  have heldA (t : Nat) (ht : t≤m) : (Q t).tapeA=y.tapeA := by
    funext w
    exact (texFixedSecondLiftBankHoldsIfRawPrefixHolds P raw z w m).1
      (rawHeldA w) t ht
  have physExterior (w : Int) (outside : ∀ i<m,w≠y.headB+Int.ofNat i)
      (t : Nat) (ht : t≤m) : (Q t).tapeB w=y.tapeB w := by
    have rawHeld (i : Nat) (hi : i≤m) : (S i).tapeB w=(S 0).tapeB w :=
      (visits i hi).1.exterior w (fun j hj=>outside j (lt_of_lt_of_le hj hi))
    exact (texFixedSecondLiftBankHoldsIfRawPrefixHolds P raw z w m).2 rawHeld t ht
  have outsideReturn (i : Nat) (hi : i<m) : Bc-1≠y.headB+Int.ofNat i := by
    intro bad
    simp only [Int.ofNat_eq_natCast] at headRel bad
    omega
  have outsideChild (i : Nat) (hi : i<m) : Bc≠y.headB+Int.ofNat i := by
    intro bad
    simp only [Int.ofNat_eq_natCast] at headRel bad
    omega
  have stateEq (t : Nat) : (Q t).state=(S t).state :=
    congrArg (fun v : Configuration 2 (ConsumedPackedA a) (ConsumedPackedB b)=>v.state) (project t)
  have firstQ (t : Nat) (ht : t<m) : (Q t).state=0 := (stateEq t).trans (firstRaw t ht)
  have doneQ : (Q m).state=(1 : Fin 2) := (stateEq m).trans doneRaw
  have headEqA (t : Nat) : (Q t).headA=(S t).headA :=
    congrArg (fun v : Configuration 2 (ConsumedPackedA a) (ConsumedPackedB b)=>v.headA) (project t)
  have headEqB (t : Nat) : (Q t).headB=(S t).headB :=
    congrArg (fun v : Configuration 2 (ConsumedPackedA a) (ConsumedPackedB b)=>v.headB) (project t)
  have headA : (Q m).headA=y.headA+Int.ofNat (m-1) := by
    have minEq : min m (m-1)=m-1 := Nat.min_eq_right (by omega)
    have rawHead : (S m).headA=cp.headA+Int.ofNat (min m (m-1)) :=
      (visits m (Nat.le_refl m)).1.atA
    calc
      (Q m).headA = (S m).headA := headEqA m
      _ = cp.headA+Int.ofNat (min m (m-1)) := rawHead
      _ = cp.headA+Int.ofNat (m-1) := congrArg (fun i : Nat=>cp.headA+Int.ofNat i) minEq
      _ = y.headA+Int.ofNat (m-1) := rfl
  have headB : (Q m).headB=Bc-2 := by
    have minEq : min m (m-1)=m-1 := Nat.min_eq_right (by omega)
    have rawHead : (S m).headB=cp.headB+Int.ofNat (min m (m-1)) :=
      (visits m (Nat.le_refl m)).1.atB
    calc
      (Q m).headB = (S m).headB := headEqB m
      _ = cp.headB+Int.ofNat (min m (m-1)) := rawHead
      _ = cp.headB+Int.ofNat (m-1) := congrArg (fun i : Nat=>cp.headB+Int.ofNat i) minEq
      _ = y.headB+Int.ofNat (m-1) := rfl
      _ = Bc-2 := by
        simp only [Int.ofNat_eq_natCast] at headRel ⊢
        omega
  have visitA (t : Nat) (ht : t≤m) : ownsA (Q t).headA := by
    rw [headEqA t]
    exact (visits t ht).2.1
  have visitB (t : Nat) (ht : t≤m) : ownsB (Q t).headB := by
    rw [headEqB t]
    exact (visits t ht).2.2.1
  have field (w : Int) : P.readB ((Q m).tapeB w)=(S m).tapeB w :=
    congrArg (fun v : Configuration 2 (ConsumedPackedA a) (ConsumedPackedB b)=>v.tapeB w) (project m)
  have ink (i : Nat) (hi : i<m) :
      unitRulerBits (P.readB ((Q m).tapeB (y.headB+Int.ofNat i)))=
        rulerTwoBits (decide (i=0)) (decide (i+1=m)) := by
    let w := y.headB+Int.ofNat i
    have put : (S m).tapeB w=D.putB (cp.tapeB w) (decide (i=0)) (decide (i+1=m)) :=
      (visits m (Nat.le_refl m)).1.written i hi
    have bits : unitRulerBits (D.putB (cp.tapeB w) (decide (i=0)) (decide (i+1=m)))=
        rulerTwoBits (decide (i=0)) (decide (i+1=m)) :=
      (unitRulerPackFields (consumedInnerPositive b hb0)
        (unitRulerOld (consumedInnerPositive b hb0) (cp.tapeB w))
        (rulerTwoBits (decide (i=0)) (decide (i+1=m)))).2
    exact (congrArg (fun v : Fin (ConsumedPackedB b)=>unitRulerBits v)
      ((field w).trans put)).trans bits
  have splice := runPhaseSpliceAtFirst old dep gate (0 : Fin 2) c cut hit earlier
  have oldPrefix (t : Nat) (ht : t≤cut) :
      M t=phaseSpliceOldCfg 2 (run old c t) := splice.1 t ht
  have suffix (i : Nat) :
      M (cut+(i+1))=phaseSpliceNewCfg q (Q (i+1)) := splice.2 i
  have paid : out=phaseSpliceNewCfg q (Q m) := by
    have h := suffix (m-1)
    rw [show m-1+1=m by omega] at h
    exact h
  have firstPaid (t : Nat) (ht : t<cut+m) :
      (M t).state≠phaseSpliceNewMode q (1 : Fin 2) := by
    intro bad
    by_cases le : t≤cut
    · rw [oldPrefix t le] at bad
      have vals := congrArg (fun k : Fin (q+2)=>k.val) bad
      have bound := (run old c t).state.isLt
      change (run old c t).state.val=q+1 at vals
      omega
    · let i := t-cut-1
      have date : cut+(i+1)=t := by dsimp [i]; omega
      have before : i+1<m := by omega
      rw [←date,suffix i] at bad
      have vals := congrArg (fun k : Fin (q+2)=>k.val) bad
      change q+(Q (i+1)).state.val=q+1 at vals
      have val0 := congrArg (fun k : Fin 2=>k.val) (firstQ (i+1) before)
      change (Q (i+1)).state.val=0 at val0
      omega
  refine ⟨firstPaid,?_,?_,?_,?_,?_,?_⟩
  · rw [paid]
    change phaseSpliceNewMode q (Q m).state=_
    rw [doneQ]
  · rw [paid]; exact headA
  · rw [paid]; exact headB
  · intro i hi
    rw [paid]
    exact ink i hi
  · intro i hi
    cases i with
    | zero =>
      change ownsA (M cut).headA ∧ ownsB (M cut).headB ∧
        (M cut).tapeA=y.tapeA ∧ (M cut).tapeB (Bc-1)=y.tapeB (Bc-1) ∧
        (M cut).tapeB Bc=y.tapeB Bc
      have reached : M cut=phaseSpliceOldCfg 2 y := oldPrefix cut (Nat.le_refl cut)
      rw [reached]
      have a0 := ownA 0 positive
      have b0 := (ownB 0 positive).1
      change ownsA (y.headA+0) at a0
      change ownsB (y.headB+0) at b0
      rw [Int.add_zero] at a0 b0
      exact ⟨a0,b0,rfl,rfl,rfl⟩
    | succ j =>
      rw [suffix j]
      exact ⟨visitA (j+1) hi,visitB (j+1) hi,heldA (j+1) hi,
        physExterior (Bc-1) outsideReturn (j+1) hi,physExterior Bc outsideChild (j+1) hi⟩

  · intro w outside
    rw [paid]
    exact physExterior w outside m (Nat.le_refl _)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Newly derived conditional post-placement consumer. Starting from the
genuinely placed configuration of the old physical table, pay m actual
B-deposit ticks and m actual A-only rewind ticks on the same run.
The explicit B origin relation comes from the revised placed B0 and Bc;
this is not a claim about the unavailable historical atLow interface. -/
theorem texFixedConcreteFirstPlacementToFixedShortHighConsumerWithExterior {q a b r p : Nat}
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
    (∀ i≤m,ownsA (R (cut+m+i)).headA ∧ ownsB (R (cut+m+i)).headB) ∧
    (∀ w,(∀ i<m,w≠y.headB+Int.ofNat i) → (mid (cut+m)).tapeB w=y.tapeB w) := by
  intro P loA y headRel chart ownA ownB dep J mid rewind T R stop
  obtain ⟨firstDep,hitDep,headDepA,headDepB,ink,depVisits,exterior⟩ :=
    texFixedConcretePostPlacementDepositConsumerWithExterior ha0 hb0 ha hb hA hr hp hB hbody hret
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
  refine ⟨heldMid,earlyFinal,finalEq,keepReturn,keepChild,ink,?_,?_,exterior⟩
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

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Genuine arbitrary first reached original q145 header cut. Only
layout-derived ownership is still supplied; no later state, tape image,
clock, or short-high marker is a premise. This theorem binds both
positive and zero first-header measurements without changing their
original dispatcher. -/
theorem texFixedActualOriginalExpandedMeasuredAfter146WithExteriorMaterial {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (old : Table 146 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (c : Configuration 146 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (cut n L m : Nat) (mp : 0<m) (fits : m≤L)
    (hit : (run old c cut).state=phaseSpliceNewMode 144 (1 : Fin 2))
    (first : ∀ t<cut,(run old c t).state≠phaseSpliceNewMode 144 (1 : Fin 2))
    (ownsA ownsB scratchB : Int→Prop) :
    let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
    let shortLoA := fun w=>rulerLowBit (unitRulerBits (P.readA w))
    let shortHiA := fun w=>rulerHighBit (unitRulerBits (P.readA w))
    let longLo := fun w : Fin (TexFixedSecondFullA r a)=>
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))
    let longHi := fun w : Fin (TexFixedSecondFullA r a)=>
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))
    let x := run old c cut
    let B0 := x.headB+Int.ofNat (4*L+1+((n+1)*m-1))
    let Bc := x.headB+Int.ofNat (4*L+1+(n+2)*m)
    (∀ i<L,let w:=x.tapeA (x.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L)) →
    (∀ i<m,let w:=x.tapeA (x.headA+Int.ofNat i)
      shortLoA w=decide (i=0) ∧ shortHiA w=decide (i+1=m)) →
    (∀ i<L,ownsA (x.headA+Int.ofNat i)) →
    (∀ i≤4*L+1+((n+1)*m-1),ownsB (x.headB+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    let q := 146+(18+4*(n+1))
    let T := texFixedActualOriginalExpandedAfter146MeasuredMaterial ha0 hb0 ha hb hA hr hp hB hbody hret old n
    let R := run T (texFixedActualOriginalExpandedSeedMaterial n c)
    let placement := 4*(L+L)+1+(n+1)*(m+m)
    let placed := cut+placement
    let stop := phaseSpliceNewMode (q+2) (1:Fin 2)
    let final := R (placed+m+m)
    (∀ t<placed+m+m,(R t).state≠stop) ∧ final.state=stop ∧
    final.headA=x.headA ∧ final.headB=Bc-2 ∧ final.tapeA=x.tapeA ∧
    final.tapeB (Bc-1)=x.tapeB (Bc-1) ∧ final.tapeB Bc=x.tapeB Bc ∧
    (∀ i<m,unitRulerBits (P.readB (final.tapeB (B0+Int.ofNat i)))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m))) ∧
    (∀ i≤placement,ownsA (R (cut+i)).headA ∧ ownsB (R (cut+i)).headB) ∧
    (∀ i≤m,ownsA (R (placed+i)).headA ∧ ownsB (R (placed+i)).headB ∧
      (R (placed+i)).tapeB (Bc-1)=x.tapeB (Bc-1) ∧
      (R (placed+i)).tapeB Bc=x.tapeB Bc) ∧
    (∀ i≤m,ownsA (R (placed+m+i)).headA ∧ ownsB (R (placed+m+i)).headB) ∧
    (∀ w,(∀ i<m,w≠B0+Int.ofNat i) → final.tapeB w=x.tapeB w) := by
  intro P shortLoA shortHiA longLo longHi x B0 Bc long short aGrant bGrant writeGrant
    q T R placement placed stop final
  let psize := 18+4*(n+1)
  let Q := texFixedActualExpandedPlacementTableMaterial ha hA hr n old
  let placedStop := phaseSpliceNewMode 146 (⟨psize-1,by dsimp [psize]; omega⟩ : Fin psize)
  let seed := phaseSpliceOldCfg psize c
  let y := run Q seed placed
  obtain ⟨_,earlyPlaced,land,visits,headRelation,source,ownSource,_,_⟩ :=
    texFixedActualExpandedPlacementReachedLowMaterial ha hA hr old c cut n L m mp fits hit first
      ownsA ownsB long short aGrant bGrant
  have atPlaced : y=⟨placedStop,x.tapeA,x.tapeB,x.headA,B0⟩ := land
  have hitPlaced : y.state=placedStop := congrArg (fun z : Configuration q _ _=>z.state) atPlaced
  have ownDest (i : Nat) (hi : i<m) : ownsB (y.headB+Int.ofNat i) ∧ scratchB (y.headB+Int.ofNat i) := by
    rw [atPlaced]
    exact writeGrant i hi
  obtain ⟨heldMid,earlyFinal,landFinal,keepReturn,keepChild,ink,depVisits,rewVisits,exterior⟩ :=
    texFixedConcreteFirstPlacementToFixedShortHighConsumerWithExterior ha0 hb0 ha hb hA hr hp hB hbody hret
      Q seed placedStop placed m Bc mp hitPlaced earlyPlaced ownsA ownsB scratchB
      headRelation source ownSource ownDest
  let dep := texFixedSecondLiftBank P
    (rulerSingleCopyTable (packedRulerDouble a (UnitRulerB b) ha0 (consumedInnerPositive b hb0)))
  let J := phaseSpliceTable Q dep placedStop (0:Fin 2)
  let mid := run J (phaseSpliceOldCfg 2 seed)
  have sameBefore := (runPhaseSpliceAtFirst Q dep placedStop (0:Fin 2) seed placed hitPlaced earlyPlaced).1
  have finalEq : final=⟨stop,y.tapeA,(mid (placed+m)).tapeB,y.headA,Bc-2⟩ := landFinal
  change (mid (placed+m)).tapeB (Bc-1)=y.tapeB (Bc-1) at keepReturn
  change (mid (placed+m)).tapeB Bc=y.tapeB Bc at keepChild
  change (∀ i<m,unitRulerBits (P.readB ((mid (placed+m)).tapeB (y.headB+Int.ofNat i)))=
    rulerTwoBits (decide (i=0)) (decide (i+1=m))) at ink
  change (∀ i≤m,ownsA (R (placed+i)).headA ∧ ownsB (R (placed+i)).headB ∧
    (R (placed+i)).tapeB (Bc-1)=y.tapeB (Bc-1) ∧
    (R (placed+i)).tapeB Bc=y.tapeB Bc) at depVisits
  rw [atPlaced] at finalEq keepReturn keepChild ink depVisits
  refine ⟨earlyFinal,?_,?_,?_,?_,?_,?_,?_,?_,depVisits,rewVisits,?_⟩
  · rw [finalEq]
  · rw [finalEq]
  · rw [finalEq]
  · rw [finalEq]
  · rw [finalEq]; exact keepReturn
  · rw [finalEq]; exact keepChild
  · rw [finalEq]; exact ink
  · intro i hi
    have outerPrefix : R (cut+i)=phaseSpliceOldCfg 2 (mid (cut+i)) :=
      heldMid (cut+i) (by dsimp [placed]; omega)
    have innerPrefix : mid (cut+i)=phaseSpliceOldCfg 2 (run Q seed (cut+i)) :=
      sameBefore (cut+i) (by dsimp [placed]; omega)
    rw [outerPrefix,innerPrefix]
    exact visits i hi

  · intro w clear
    rw [finalEq]
    have outClear : ∀ i<m,w≠y.headB+Int.ofNat i := by
      rw [atPlaced]
      exact clear
    have eq : (mid (placed+m)).tapeB w=y.tapeB w := exterior w outClear
    rw [atPlaced] at eq
    exact eq

end TwoTapes.Physical.Preparation
