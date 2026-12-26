module
public import WindowTexOriginalAbsoluteMountedCorrectedFromActualEntry
public import WindowTexMountOriginalPhysicalChildAtAbsoluteGate
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The native actual entered-116 theorem gives an exact local
physical view of the original child as well. The view starts at
the real parent gate and uses identical complete physical words,
not a synthetic seed or differently wrapped child. Both corrected
cases retain the original header home and genuine short shelf. -/
theorem texOriginalAbsoluteMountedCorrectedLocalPhysicalView {n a b pa pb aRaw bRaw : Nat}
    {U : UnaryCountCodec a b pa pb} (V : UnaryCountRulerView U)
    (C : UnaryFramePaintCodec a b aRaw) (D : UnaryFramePaintCodec b a bRaw)
    (F : LiteralShortCopyFields (p:=4) U)
    (aPaintMatches : C.lowB=V.lowB) (bPaintMatches : D.lowB=C.lowA)
    (countFields : ∀ x y,D.keepA x=D.keepA y →
      U.keepB x=U.keepB y ∧ U.consumed x=U.consumed y)
    (hold : ∀ (w : Fin b) (v : Bool), F.live (U.putCount w v)=F.live w ∧
      F.first (U.putCount w v)=F.first w ∧ F.last (U.putCount w v)=F.last w)
    (ab ba : Table 6 a b) (banks : unaryCountLocalBankLaw V ab ba)
    (old : Table n a b) (gate : Fin n)
    (seed : Configuration (n+116) a b) (start s : Nat) (positive : 0<s)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease : Int → Prop)
    (countLow : ∀ y v,V.lowB (U.putCount y v)=V.lowB y)
    (countHigh : ∀ y v,V.highB (U.putCount y v)=V.highB y) :
    let Bank := texOriginalFixedCarrierQ28Bank V C D ab ba
    let tail := literalShortCycleSuffix (literalScaleCycleTable F)
    let T5 := unaryBReturnShortTable Bank (literalShortCopyInstall (literalShortCopyTable F) tail)
    let Child := literalFinalQ100Table T5 (literalExtraTrimTable F)
    let T := phaseSpliceTable old Child gate (0 : Fin 116)
    let R := run T seed
    let c := R start
    let L := 2^s
    let q50 := unaryCountCompleteAt s+L+L+L+L+1+2*s
    let e := texShortExponent s
    c.state=phaseSpliceOldMode 116 gate →
    unaryCountHeader U c.tapeB c.headB s →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    let localSeed := phaseSpliceView (0 : Fin 116) c
    ∃ first, q50<first ∧
      first≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
        extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
      (∀ t<first,(run Child localSeed t).state≠114 ∧ (run Child localSeed t).state≠115) ∧
      let z := run Child localSeed first
      z.state=(if e=0 then 115 else 114) ∧ z.headA=localSeed.headA ∧ z.headB=localSeed.headB ∧
      literalShortExtent F z.headB z.tapeB e ∧ unaryCountHeader U z.tapeB z.headB s ∧
      unaryLiveCount (unaryHalfOldLive U z.tapeB z.headB) s=0 := by
  intro Bank tail T5 Child T R c L q50 e atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant localSeed
  obtain ⟨first,late,bound,early,mode,atA,atB,shelf,kept,quiet⟩ :=
    texOriginalAbsoluteMountedCorrectedFromActualEntry V C D F aPaintMatches bPaintMatches countFields hold
      ab ba banks old gate seed start s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      countLow countHigh atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant
  have mirror (t : Nat) (hp : 0<t) : R (start+t)=phaseSpliceNewCfg n (run Child localSeed t) :=
    texMountOriginalPhysicalChildAtAbsoluteGate old Child gate (0 : Fin 116) seed start atGate t hp
  have final : R (start+first)=phaseSpliceNewCfg n (run Child localSeed first) :=
    mirror first (Nat.zero_lt_of_lt late)
  refine ⟨first,late,bound,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    by_cases tz : t=0
    · subst t
      change (0 : Fin 116)≠114 ∧ (0 : Fin 116)≠115
      decide
    · have h : (R (start+t)).state≠phaseSpliceNewMode n (114 : Fin 116) ∧
          (R (start+t)).state≠phaseSpliceNewMode n (115 : Fin 116) :=
        early t (Nat.pos_of_ne_zero tz) ht
      rw [mirror t (Nat.pos_of_ne_zero tz)] at h
      exact ⟨fun bad=>h.1 (congrArg (phaseSpliceNewMode n) bad),
        fun bad=>h.2 (congrArg (phaseSpliceNewMode n) bad)⟩
  · have h : (R (start+first)).state=phaseSpliceNewMode n (if e=0 then 115 else 114) := mode
    rw [final] at h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  · have h : (R (start+first)).headA=c.headA := atA
    rw [final] at h
    exact h
  · have h : (R (start+first)).headB=c.headB := atB
    rw [final] at h
    exact h
  · have h : literalShortExtent F (R (start+first)).headB (R (start+first)).tapeB e := shelf
    rw [final] at h
    exact h
  · have h : unaryCountHeader U (R (start+first)).tapeB (R (start+first)).headB s := kept
    rw [final] at h
    exact h
  · have h : unaryLiveCount (unaryHalfOldLive U (R (start+first)).tapeB (R (start+first)).headB) s=0 := quiet
    rw [final] at h
    exact h

end TwoTapes.Physical.Preparation
