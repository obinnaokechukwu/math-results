module
public import WindowUnaryBFieldFromReverseTraceCut
public import WindowUnaryBReturnFromMeasuredStripe
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Literal q25→q27→q28 steps with a once-chosen B painter lens on the
already reserved B carrier. The optional extra fields are accounted for in
D.keepA and are not allocated again when the runtime enters a child. -/
theorem texOriginalFixedCarrierQ28FromActualQ25 {a b raw : Nat}
    (old : Table 26 a b) (D : UnaryFramePaintCodec b a raw)
    (seed : Configuration 26 a b)
    (cut L : Nat) (A B : Int) (positive : 0<L)
    (early : ∀ t<cut,(run old seed t).state≠25)
    (q25 : (run old seed cut).state=25)
    (atA : (run old seed cut).headA=unaryCountAddress A (L-1))
    (atB : (run old seed cut).headB=B)
    (low : ∀ i<L,D.lowB ((run old seed cut).tapeA
      ((run old seed cut).headA-Int.ofNat i))=decide (i+1=L))
    (ownsA ownsB writeStripe : Int → Prop)
    (readA : ∀ i<L,ownsA (unaryCountAddress A i))
    (readB : ∀ i<L,ownsB (unaryCountAddress B i))
    (grant : ∀ i<L,writeStripe (unaryCountAddress B i)) :
    let Base := unaryBFieldPaintTable old D
    let T := unaryBReturnTable Base D.lowA
    let R := run T (unaryBReturnOldCfg (unaryBFieldOldCfg seed))
    let x := R (cut+L+L)
    let v := run old seed cut
    (∀ t≤cut,R t=unaryBReturnOldCfg (unaryBFieldOldCfg (run old seed t))) ∧
    (∀ t<cut+L+L,(R t).state≠28) ∧
    x.state=28 ∧ x.headA=A ∧ x.headB=B ∧ x.tapeA=v.tapeA ∧
    (∀ z,D.keepA (x.tapeB z)=D.keepA (v.tapeB z)) ∧
    (∀ i<L,let z := unaryCountAddress B i
      writeStripe z ∧ x.tapeB z=D.stampA (v.tapeB z) (decide (i=0)) (decide (i+1=L))) ∧
    (∀ z,(∀ i<L,z≠unaryCountAddress B i) → x.tapeB z=v.tapeB z) := by
  intro Base T R x v
  let seed28 := unaryBFieldOldCfg seed
  let mark := run Base seed28 (cut+L)
  obtain ⟨older,earlyStripe,frame,arrived,aAt,bAt,stamp,outside⟩ :=
    unaryBFieldFromReverseTraceCut old D seed cut L A B positive early q25 atA atB low
      ownsA ownsB writeStripe readA readB grant
  have before (t : Nat) (ht : t<cut+L) : (run Base seed28 t).state≠27 := by
    by_cases oldTime : t≤cut
    · have tracked : run Base seed28 t=unaryBFieldOldCfg (run old seed t) := older t oldTime
      rw [tracked]
      intro impossible
      have value := congrArg (fun mode : Fin 28 => mode.val) impossible
      change (run old seed t).state.val=27 at value
      have range := (run old seed t).state.isLt
      omega
    · let i := t-cut
      have whereAt : t=cut+i := by dsimp [i]; omega
      have inRange : i<L := by dsimp [i]; omega
      rw [whereAt]
      exact earlyStripe i inRange
  have authoredLow (i : Nat) (bound : i<L) :
      D.lowA (mark.tapeB (unaryCountAddress B i))=decide (i=0) := by
    have wrote : mark.tapeB (unaryCountAddress B i)=
        D.stampA (v.tapeB (unaryCountAddress B i)) (decide (i=0)) (decide (i+1=L)) := stamp i bound
    rw [wrote,D.wroteLow]
  obtain ⟨beforeReturn,near,returnEnd⟩ :=
    unaryBReturnFromMeasuredStripe Base D.lowA seed28 (cut+L) L A B positive before
      arrived aAt bAt authoredLow ownsA ownsB (readA 0 positive) readB
  have endPose : x=(⟨28,mark.tapeA,mark.tapeB,A,B⟩ : Configuration 29 a b) := returnEnd
  have stateBefore (t : Nat) (ht : t<cut+L+L) : (R t).state≠28 := by
    by_cases earlyRet : t≤cut+L
    · have here : R t=unaryBReturnOldCfg (run Base seed28 t) := beforeReturn t earlyRet
      rw [here]
      intro impossible
      have value := congrArg (fun mode : Fin 29 => mode.val) impossible
      change (run Base seed28 t).state.val=28 at value
      have valid := (run Base seed28 t).state.isLt
      omega
    · let i := t-(cut+L)
      have window : i<L := by dsimp [i]; omega
      have eq : t=(cut+L)+i := by dsimp [i]; omega
      have here : R (cut+L+i)=
          ⟨(if i=L then 28 else 27),mark.tapeA,mark.tapeB,A,unaryCountAddress B (L-1-i)⟩ :=
        (near i (Nat.le_of_lt window)).1
      rw [eq,here,ite_eq_right (Nat.ne_of_lt window)]
      change (27 : Fin 29)≠28
      decide
  refine ⟨?_,stateBefore,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    have first : R t=unaryBReturnOldCfg (run Base seed28 t) :=
      beforeReturn t (ht.trans (Nat.le_add_right _ _))
    exact first.trans (congrArg unaryBReturnOldCfg (older t ht))
  · exact congrArg (fun s : Configuration 29 a b => s.state) endPose
  · exact congrArg (fun s : Configuration 29 a b => s.headA) endPose
  · exact congrArg (fun s : Configuration 29 a b => s.headB) endPose
  · rw [endPose]
    exact (frame L (Nat.le_refl _)).2.2.1
  · intro z
    rw [endPose]
    exact (frame L (Nat.le_refl _)).2.2.2 z
  · intro i hi
    refine ⟨grant i hi,?_⟩
    rw [endPose]
    exact stamp i hi
  · intro z unowned
    rw [endPose]
    exact outside z unowned

end TwoTapes.Physical.Preparation
