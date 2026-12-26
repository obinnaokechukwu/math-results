module

public import WindowTexOriginalCorrectingQ100PreservesPaidOldPrefix
public import WindowUnaryLiteralT5FirstCorrectedExitFromAuthoredQ50
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texOriginalCorrectedMountAppend {q a b : Nat} (T : Table q a b)
    (seed : Configuration q a b) (first rest : Nat) :
    run T seed (first+rest)=run T (run T seed first) rest := by
  induction rest with
  | zero => rfl
  | succ t ih => exact congrArg (step T) ih

theorem texOriginalQ50ConsumedProgressGivesLiveCount {a b pa pb : Nat}
    (U : UnaryCountCodec a b pa pb) (tape : Int → Fin b) (B : Int) (s : Nat)
    (progress : unaryCountProgress U tape B s s) :
    unaryLiveCount (unaryHalfOldLive U tape B) s=s := by
  have bits (i : Nat) (h : i<s) :
      unaryHalfOldLive U tape B i=true := by
    change U.consumed (tape (unaryCountAddress B i))=true
    exact (progress i h).trans (decide_eq_true h)
  have count (t : Nat) (h : t≤s) :
      unaryLiveCount (unaryHalfOldLive U tape B) t=t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [unaryLiveCount,ih (by omega),bits t (by omega)]
      rfl
  exact count s (Nat.le_refl _)

/-- The actual old host enters the once-chosen 116-wide child. Native
literal corrections reach their first real 114/115 in the same absolute
trace without leaving the mounted child alphabet. The q50 seed is a
view of that very old gate configuration, not a matched endpoint of an
unrelated Fin391 trace. -/
theorem texOriginalAbsoluteMountedCorrectedFromActualQ50 {n a b pa pb : Nat}
    {U : UnaryCountCodec a b pa pb} (F : LiteralShortCopyFields (p:=4) U)
    (hold : ∀ (w : Fin b) (v : Bool), F.live (U.putCount w v)=F.live w ∧
      F.first (U.putCount w v)=F.first w ∧ F.last (U.putCount w v)=F.last w)
    (old : Table n a b) (gate : Fin n) (startBank : Table 29 a b)
    (seed : Configuration (n+116) a b) (start paid s : Nat) (positive : 0<s)
    (ownsA ownsB scratchB : Int → Prop) :
    let Local := unaryBReturnShortTable startBank
      (literalShortCopyInstall (literalShortCopyTable F) (literalShortCycleSuffix (literalScaleCycleTable F)))
    let Child := literalFinalQ100Table Local (literalExtraTrimTable F)
    let T := phaseSpliceTable old Child gate (0 : Fin 116)
    let R := run T seed
    let c := phaseSpliceView (0 : Fin 102) (R start)
    let x := run Local c paid
    let e := texShortExponent s
    (R start).state=phaseSpliceOldMode 116 gate →
    (∀ t<paid,(run Local c t).state≠100) →
    x.state=50 →
    unaryCountHeader U x.tapeB x.headB s →
    literalShortExtent F x.headB x.tapeB s →
    unaryCountProgress U x.tapeB x.headB s s →
    ownsA x.headA →
    (∀ i<s,ownsB (unaryCountAddress x.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress x.headB i)) →
    ∃ first, paid<first ∧
      first≤paid+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
        extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
      (∀ t,0<t → t<first →
        (R (start+t)).state≠phaseSpliceNewMode n (114 : Fin 116) ∧
        (R (start+t)).state≠phaseSpliceNewMode n (115 : Fin 116)) ∧
      let z := R (start+first)
      z.state=phaseSpliceNewMode n (if e=0 then 115 else 114) ∧
      z.headA=x.headA ∧ z.headB=x.headB ∧ z.tapeA=x.tapeA ∧
      literalShortExtent F z.headB z.tapeB e ∧ unaryCountHeader U z.tapeB z.headB s ∧
      unaryLiveCount (unaryHalfOldLive U z.tapeB z.headB) s=0 := by
  intro Local Child T R c x e atGate before100 at50 header extent progress ownA readB writeB
  let frame := phaseSpliceView gate (R start)
  have gateEq : R start=phaseSpliceOldCfg 116 frame := by
    change R start=⟨phaseSpliceOldMode 116 gate,(R start).tapeA,(R start).tapeB,(R start).headA,(R start).headB⟩
    exact congrArg (fun q => (⟨q,(R start).tapeA,(R start).tapeB,(R start).headA,(R start).headB⟩ :
      Configuration (n+116) a b)) atGate
  have localSeed : phaseSpliceView (0 : Fin 116) frame=literalFinalPrefixCfg c := rfl
  obtain ⟨_,splice⟩ := runPhaseSpliceAtFirst old Child gate (0 : Fin 116) frame 0 rfl
    (fun i hi => (Nat.not_lt_zero i hi).elim)
  have mounted (t : Nat) (pos : 0<t) :
      R (start+t)=phaseSpliceNewCfg n (run Child (literalFinalPrefixCfg c) t) := by
    change run T seed (start+t)=_
    rw [texOriginalCorrectedMountAppend]
    change run T (R start) t=_
    rw [gateEq]
    let j := t-1
    have eq : j+1=t := by dsimp [j]; omega
    have h := splice j
    have zero : run old frame 0=frame := rfl
    rw [Nat.zero_add,zero,localSeed,eq] at h
    exact h
  obtain ⟨first,cap,earlier,mode,atA,atB,tapeA,short,head,empty⟩ :=
    literalT5FirstCorrectedExitFromAuthoredQ50 F hold startBank c paid s positive ownsA ownsB scratchB
      at50 header extent (texOriginalQ50ConsumedProgressGivesLiveCount U x.tapeB x.headB s progress)
      ownA readB writeB
  have strict : paid<first := by
    by_contra h
    have inside : first≤paid := by omega
    have kept := texOriginalCorrectingQ100PreservesPaidOldPrefix Local (literalExtraTrimTable F)
      c paid before100 first inside
    change (run Child (literalFinalPrefixCfg c) first).state=(if e=0 then 115 else 114) at mode
    rw [kept] at mode
    have scalar := congrArg Fin.val mode
    have limit := (run Local c first).state.isLt
    by_cases zero : e=0
    · rw [ite_eq_left zero] at scalar
      change (run Local c first).state.val=115 at scalar
      omega
    · rw [ite_eq_right zero] at scalar
      change (run Local c first).state.val=114 at scalar
      omega
  refine ⟨first,strict,cap,?_,?_⟩
  · intro t ht lt
    rw [mounted t ht]
    have h := earlier t lt
    constructor
    · intro bad
      apply h.1
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val bad))
    · intro bad
      apply h.2
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val bad))
  · rw [mounted first (by omega)]
    exact ⟨congrArg (phaseSpliceNewMode n) mode,atA,atB,tapeA,short,head,empty⟩

end TwoTapes.Physical.Preparation
