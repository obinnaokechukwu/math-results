module
public import WindowTexFixedSecondBankHeldPhysical
public import WindowUnaryShortStageOnA
public import WindowUnaryLiteralSecondRulerGateExclusion
public import WindowPhysicalPhasePredicateSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texFixedMeasuredCopyLiftAObserverRun {n a b x y : Nat} {α : Type}
    (P : TexFixedSecondBankLanes a b x y) (O : Fin a→α)
    (hold : ∀ w v,O (P.putA w v)=O w)
    (raw : Table n x y) (c : Configuration n a b) (t : Nat) (z : Int) :
    O ((run (texFixedSecondLiftBank P raw) c t).tapeA z)=O (c.tapeA z) := by
  induction t with
  | zero => rfl
  | succ i ih =>
    let q := run (texFixedSecondLiftBank P raw) c i
    let u := q.tapeA q.headA
    let row := raw q.state (P.readA u) (P.readB (q.tapeB q.headB))
    have one : O ((step (texFixedSecondLiftBank P raw) q).tapeA z)=O (q.tapeA z) := by
      change O (overwrite q.tapeA q.headA
        (if row.writeA=P.readA u then u else P.putA u row.writeA) z)=O (q.tapeA z)
      by_cases same : z=q.headA
      · subst z
        simp only [overwrite,ite_true]
        split
        · rfl
        · exact hold u row.writeA
      · simp only [overwrite,ite_eq_right same]
    exact one.trans ih

/-- Newly derived consumer-compatible measured copy. The same physical
q138 prefix and literal two-row short ruler bank pay exactly m ticks to
q139; no unused historical output and no placement is asserted. -/
theorem texFixedConcreteSecondCopyGateTo139Consumer {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (old : Table 138 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (c : Configuration 138 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (cut m : Nat) (positive : 0<m)
    (hit : literalSecondCopyGate (run old c cut).state)
    (earlier : ∀ t<cut,¬literalSecondCopyGate (run old c t).state)
    (ownsA ownsB scratchA : Int→Prop) :
    let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
    let x := run old c cut
    (∀ i<m,let w:=P.readB (x.tapeB (x.headB+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m)) →
    (∀ i<m,ownsA (x.headA+Int.ofNat i) ∧ scratchA (x.headA+Int.ofNat i)) →
    (∀ i<m,ownsB (x.headB+Int.ofNat i)) →
    let copy := texFixedSecondLiftBank P
      (unaryShortStageOnATable a (UnitRulerB b) ha0 (consumedInnerPositive b hb0))
    let T := phaseSpliceWhenTable old copy literalSecondCopyGate (0 : Fin 2)
    let R := run T (phaseSpliceOldCfg 2 c)
    let out := R (cut+m)
    (∀ t<cut+m,(R t).state≠phaseSpliceNewMode 138 (1 : Fin 2)) ∧
    out.state=phaseSpliceNewMode 138 (1 : Fin 2) ∧
    out.headA=x.headA+Int.ofNat (m-1) ∧ out.headB=x.headB+Int.ofNat (m-1) ∧
    out.tapeB=x.tapeB ∧
    (∀ i<m,unitRulerBits (P.readA (out.tapeA (x.headA+Int.ofNat i)))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m))) ∧
    (∀ z,unitRulerBits (texPreparedChildRawA hA hr (out.tapeA z))=
      unitRulerBits (texPreparedChildRawA hA hr (x.tapeA z))) ∧
    (∀ z,unitRulerOld ha0 (P.readA (out.tapeA z))=unitRulerOld ha0 (P.readA (x.tapeA z))) := by
  intro P x chart grantA readB copy T R out
  let raw := unaryShortStageOnATable a (UnitRulerB b) ha0 (consumedInnerPositive b hb0)
  let z := phaseSpliceView (0 : Fin 2) x
  let cp := texFixedSecondBankProject P z
  let Q := run (texFixedSecondLiftBank P raw) z
  let S := run raw cp
  have project (t : Nat) : texFixedSecondBankProject P (Q t)=S t :=
    texFixedSecondBankProjectRun P raw z t
  obtain ⟨visits,firstRaw,doneRaw,inkRaw⟩ :=
    unaryShortStageOnA ha0 (consumedInnerPositive b hb0) cp m positive rfl
      chart ownsA ownsB scratchA grantA readB
  have rawB (w : Int) (t : Nat) (ht : t≤m) : (S t).tapeB w=(S 0).tapeB w := by
    obtain ⟨_,_,_,_,_,_,held,_,_⟩ := visits t ht
    exact congrFun held w
  have heldB : (Q m).tapeB=x.tapeB := by
    funext w
    exact (texFixedSecondLiftBankHoldsIfRawPrefixHolds P raw z w m).2
      (rawB w) m (Nat.le_refl m)
  have stateEq (t : Nat) : (Q t).state=(S t).state :=
    congrArg (fun v : Configuration 2 (ConsumedPackedA a) (ConsumedPackedB b)=>v.state) (project t)
  have firstQ (t : Nat) (ht : t<m) : (Q t).state=0 := (stateEq t).trans (firstRaw t ht)
  have doneQ : (Q m).state=(1 : Fin 2) := (stateEq m).trans doneRaw
  obtain ⟨_,rawHA,rawHB,_,_,_,_,rawWidth,_⟩ := visits m (Nat.le_refl m)
  have headA : (Q m).headA=x.headA+Int.ofNat (m-1) := by
    have h := congrArg (fun v : Configuration 2 (ConsumedPackedA a) (ConsumedPackedB b)=>v.headA) (project m)
    change (Q m).headA=(S m).headA at h
    have eq : (S m).headA=cp.headA+Int.ofNat (min m (m-1)) := rawHA
    have minEq : min m (m-1)=m-1 := Nat.min_eq_right (by omega)
    calc
      (Q m).headA = (S m).headA := h
      _ = cp.headA+Int.ofNat (min m (m-1)) := eq
      _ = cp.headA+Int.ofNat (m-1) := congrArg (fun i : Nat=>cp.headA+Int.ofNat i) minEq
      _ = x.headA+Int.ofNat (m-1) := rfl
  have headB : (Q m).headB=x.headB+Int.ofNat (m-1) := by
    have h := congrArg (fun v : Configuration 2 (ConsumedPackedA a) (ConsumedPackedB b)=>v.headB) (project m)
    change (Q m).headB=(S m).headB at h
    have eq : (S m).headB=cp.headB+Int.ofNat (min m (m-1)) := rawHB
    have minEq : min m (m-1)=m-1 := Nat.min_eq_right (by omega)
    calc
      (Q m).headB = (S m).headB := h
      _ = cp.headB+Int.ofNat (min m (m-1)) := eq
      _ = cp.headB+Int.ofNat (m-1) := congrArg (fun i : Nat=>cp.headB+Int.ofNat i) minEq
      _ = x.headB+Int.ofNat (m-1) := rfl
  have field (w : Int) : P.readA ((Q m).tapeA w)=(S m).tapeA w :=
    congrArg (fun v : Configuration 2 (ConsumedPackedA a) (ConsumedPackedB b)=>v.tapeA w) (project m)
  have ink (i : Nat) (hi : i<m) :
      unitRulerBits (P.readA ((Q m).tapeA (x.headA+Int.ofNat i)))=
        rulerTwoBits (decide (i=0)) (decide (i+1=m)) :=
    (congrArg (fun v : Fin (ConsumedPackedA a)=>unitRulerBits v)
      (field (x.headA+Int.ofNat i))).trans (inkRaw i hi)
  have width (w : Int) :
      unitRulerOld ha0 (P.readA ((Q m).tapeA w))=unitRulerOld ha0 (P.readA (x.tapeA w)) :=
    (congrArg (unitRulerOld ha0) (field w)).trans (rawWidth w)
  let O := fun w : Fin (TexFixedSecondFullA r a)=>unitRulerBits (texPreparedChildRawA hA hr w)
  have longPut (w : Fin (TexFixedSecondFullA r a)) (v : Fin (ConsumedPackedA a)) :
      O (P.putA w v)=O w := by
    let stamp := unitRulerPack ha v (unitRulerBits (texPreparedChildRawA hA hr w))
    have readback := (texPreparedChildReplaceRawAFields hA hr w stamp).1
    have bits := (unitRulerPackFields ha v (unitRulerBits (texPreparedChildRawA hA hr w))).2
    change unitRulerBits (texPreparedChildRawA hA hr
      (texPreparedChildReplaceRawA hA hr w stamp))=unitRulerBits (texPreparedChildRawA hA hr w)
    exact (congrArg (fun d : Fin (ConsumedPackedA (ConsumedPackedA a))=>unitRulerBits d) readback).trans bits
  have longHeld (w : Int) :
      unitRulerBits (texPreparedChildRawA hA hr ((Q m).tapeA w))=
        unitRulerBits (texPreparedChildRawA hA hr (x.tapeA w)) :=
    texFixedMeasuredCopyLiftAObserverRun P O longPut raw z m w
  have splice := runPhaseSpliceWhenAtFirst old copy literalSecondCopyGate (0 : Fin 2) c cut hit earlier
  have oldPrefix (t : Nat) (ht : t≤cut) :
      R t=phaseSpliceOldCfg 2 (run old c t) := splice.1 t ht
  have suffix (i : Nat) :
      R (cut+(i+1))=phaseSpliceNewCfg 138 (Q (i+1)) := splice.2 i
  have paid : out=phaseSpliceNewCfg 138 (Q m) := by
    have h := suffix (m-1)
    rw [show m-1+1=m by omega] at h
    exact h
  have firstPaid (t : Nat) (ht : t<cut+m) :
      (R t).state≠phaseSpliceNewMode 138 (1 : Fin 2) := by
    intro bad
    by_cases le : t≤cut
    · rw [oldPrefix t le] at bad
      have vals := congrArg (fun q : Fin 140=>q.val) bad
      have bound := (run old c t).state.isLt
      change (run old c t).state.val=138+1 at vals
      omega
    · let i := t-cut-1
      have date : cut+(i+1)=t := by dsimp [i]; omega
      have before : i+1<m := by omega
      rw [←date,suffix i] at bad
      have vals := congrArg (fun q : Fin 140=>q.val) bad
      change 138+(Q (i+1)).state.val=138+1 at vals
      have st := firstQ (i+1) before
      have val0 := congrArg (fun q : Fin 2=>q.val) st
      change (Q (i+1)).state.val=0 at val0
      omega
  refine ⟨firstPaid,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [paid]
    change phaseSpliceNewMode 138 (Q m).state=_
    rw [doneQ]
  · rw [paid]; exact headA
  · rw [paid]; exact headB
  · rw [paid]; exact heldB
  · intro i hi
    rw [paid]
    exact ink i hi
  · intro w
    rw [paid]
    exact longHeld w
  · intro w
    rw [paid]
    exact width w

end TwoTapes.Physical.Preparation
