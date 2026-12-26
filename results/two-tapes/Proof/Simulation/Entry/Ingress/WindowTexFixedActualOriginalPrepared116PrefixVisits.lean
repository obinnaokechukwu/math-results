module
public import WindowTexFixedActualOriginalPrepared116Material
public import WindowTexOriginalAbsoluteMountedCorrectedFromActualEntryWithVisits
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- All paid original entry-to-corrected visits on the actual fixed
Fin116 material. The proof-only stripe lens is identified with the
literal installed native table by the already verified row identity.
The actual selected first corrected time is unique by firstness. -/
theorem texFixedActualOriginalPrepared116PrefixVisits   {n a b r p : Nat}
    (ha : 0<ConsumedPackedA a)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r)
    (hb : 0<ConsumedPackedB (b))
    (hp : 0<p) (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))) (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (b))))

    (parent : Table n (TexFixedSecondFullA r a) (TexFixedSecondFullB p b)) (gate : Fin n)
    (seed : Configuration (n+116) (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (start s : Nat) (positive : 0<s)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease : Int→Prop) :
    let base := texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let P := phaseSpliceTable parent base gate (0 : Fin 116)
    let c := run P seed start
    let raw := packedUnaryCount (ConsumedPackedA a)
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U := texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let _S := texPreparedChildInnerShortCopyFields ha hA hr hb hs hinner hB hp hbody hret
    let L := 2^s
    c.state=phaseSpliceOldMode 116 gate →
    unaryCountHeader U c.tapeB c.headB s →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    let localSeed := phaseSpliceView (0 : Fin 116) c
    ∀ first, (∀ t<first,(run base localSeed t).state≠114 ∧ (run base localSeed t).state≠115) →
      ((run base localSeed first).state=114 ∨ (run base localSeed first).state=115) →
      ∀ t≤first, ownsA (run base localSeed t).headA ∧ ownsB (run base localSeed t).headB := by
  intro base P c raw U S L atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant localSeed
    chosen earlyChosen hitChosen
  let Vraw:=texConsumedPackedOuterRulerView ha hinner (fun _=>false) (fun _=>false) (fun _=>false)
  let V:=texPreparedBankRulerView hA hr hB hp hbody hret Vraw
  let A:=texPreparedActualAFramePainter ha hinner hr hp hA hB hbody hret
  let native:=texPreparedChildBInnerStripePainter hs hinner hB hp hbody hret A.lowA
  let ab:=texPreparedLiftSixBank hA hr hB hp hbody hret
    (rulerDoubleTable (consumedPackedAB (ConsumedPackedA a)
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))) ha hinner))
  let ba:=texPreparedLiftSixBank hA hr hB hp hbody hret
    (rulerSwapTable (rulerDoubleTable (consumedPackedBA (ConsumedPackedA a)
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))) ha hinner)))
  obtain ⟨aMatch,banks,lowKeep,highKeep,hold⟩ :=
    texPreparedActualNativeFirstCountLawBundle ha hA hr hb hs hinner hB hp hbody hret
  obtain ⟨B,bMatch,_,_,_,countFields,sameRows⟩ :=
    texNativeInnerStripeCompleteProofKeeper ha hs hinner hA hr hB hp hbody hret A.lowA
  let proofBank:=texOriginalFixedCarrierQ28Bank V A B ab ba
  let Bank:=texOriginalFixedCarrierQ28Bank V A native ab ba
  let suffix:=literalShortCopyInstall (literalShortCopyTable S) (literalShortCycleSuffix (literalScaleCycleTable S))
  let proofChild:=literalFinalQ100Table (unaryBReturnShortTable proofBank suffix) (literalExtraTrimTable S)
  have bankEq : proofBank=Bank := by
    unfold proofBank Bank texOriginalFixedCarrierQ28Bank
    exact sameRows _
  have baseEq : base=literalFinalQ100Table (unaryBReturnShortTable Bank suffix) (literalExtraTrimTable S) := rfl
  have childEq : proofChild=base := by
    change literalFinalQ100Table (unaryBReturnShortTable proofBank suffix) (literalExtraTrimTable S)=base
    rw [bankEq,baseEq]
  let Q:=run (phaseSpliceTable parent proofChild gate (0:Fin 116)) seed
  have runEq : Q=run P seed := by unfold Q P; rw [childEq]
  obtain ⟨first,late,_,early,mode,_,_,_,_,_,paidVisits⟩ :=
    texOriginalAbsoluteMountedCorrectedFromActualEntryWithVisits V A B S aMatch bMatch countFields hold
      ab ba banks parent gate seed start s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      lowKeep highKeep
      (by change (Q start).state=_; rw [runEq]; exact atGate)
      (by change unaryCountHeader U (Q start).tapeB (Q start).headB s; rw [runEq]; exact header)
      (by change ∀ i<L,ownsA (unaryCountAddress (Q start).headA i) ∧ scratchA (unaryCountAddress (Q start).headA i); rw [runEq]; exact frameA)
      (by change ∀ i<L,ownsB (unaryCountAddress (Q start).headB i) ∧ scratchB (unaryCountAddress (Q start).headB i); rw [runEq]; exact frameB)
      (by change ∀ i<s,countLease (unaryCountAddress (Q start).headB i); rw [runEq]; exact countGrant)
      (by change ∀ i<L,stripeLease (unaryCountAddress (Q start).headB i); rw [runEq]; exact stripeGrant)
      (by change ∀ i<s,shelfLease (unaryCountAddress (Q start).headB i); rw [runEq]; exact shelfGrant)
      (by change ∀ i<s,scratchB (unaryCountAddress (Q start).headB i); rw [runEq]; exact trimGrant)
  have mirror (t : Nat) (pos : 0<t) : run P seed (start+t)=phaseSpliceNewCfg n (run base localSeed t) :=
    texMountOriginalPhysicalChildAtAbsoluteGate parent base gate (0:Fin 116) seed start atGate t pos
  have firstMode : (run base localSeed first).state=(if texShortExponent s=0 then 115 else 114) := by
    change (Q (start+first)).state=_ at mode
    rw [runEq,mirror first (Nat.zero_lt_of_lt late)] at mode
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val mode))
  have firstHit : (run base localSeed first).state=114 ∨ (run base localSeed first).state=115 := by
    by_cases zero : texShortExponent s=0
    · right; simpa only [ite_eq_left zero] using firstMode
    · left; simpa only [ite_eq_right zero] using firstMode
  have firstEarly : ∀ t<first,(run base localSeed t).state≠114 ∧ (run base localSeed t).state≠115 := by
    intro t ht
    by_cases zero : t=0
    · subst t; change (0:Fin 116)≠114 ∧ (0:Fin 116)≠115; decide
    · have h:=early t (Nat.pos_of_ne_zero zero) ht
      change (Q (start+t)).state≠phaseSpliceNewMode n (114:Fin 116) ∧
        (Q (start+t)).state≠phaseSpliceNewMode n (115:Fin 116) at h
      rw [runEq,mirror t (Nat.pos_of_ne_zero zero)] at h
      exact ⟨fun bad=>h.1 (congrArg (phaseSpliceNewMode n) bad),
        fun bad=>h.2 (congrArg (phaseSpliceNewMode n) bad)⟩
  have equal : first=chosen := by
    apply Nat.le_antisymm
    · by_cases fit : first≤chosen
      · exact fit
      · have h:=firstEarly chosen (by omega)
        exact False.elim (hitChosen.elim h.1 h.2)
    · by_cases fit : chosen≤first
      · exact fit
      · have h:=earlyChosen first (by omega)
        exact False.elim (firstHit.elim h.1 h.2)
  intro t ht
  by_cases zero : t=0
  · subst t
    have a0 : ownsA c.headA := by simpa [unaryCountAddress] using (frameA 0 (Nat.two_pow_pos s)).1
    have b0 : ownsB c.headB := by simpa [unaryCountAddress] using (frameB 0 (Nat.two_pow_pos s)).1
    exact ⟨a0,b0⟩
  · have h:=paidVisits t (by omega)
    change ownsA (Q (start+t)).headA ∧ ownsB (Q (start+t)).headB at h
    rw [runEq,mirror t (Nat.pos_of_ne_zero zero)] at h
    exact h

end TwoTapes.Physical.Preparation
