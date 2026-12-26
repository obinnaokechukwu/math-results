module
public import WindowTexFixedSecondBankHeldPhysical
public import WindowUnaryRulerPackedCodec
public import WindowUnaryRulerSingleCopyMeasured
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Newly derived, conditional on the real placed configuration:
the literal physical B-deposit bank pays m ticks, preserving whole A
and both protected B cells. No placement table is asserted. -/
theorem texFixedConcretePostPlacementDepositConsumer {q a b r p : Nat}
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
      (M (cut+i)).tapeB Bc=y.tapeB Bc) := by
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
  refine ⟨firstPaid,?_,?_,?_,?_,?_⟩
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

end TwoTapes.Physical.Preparation
