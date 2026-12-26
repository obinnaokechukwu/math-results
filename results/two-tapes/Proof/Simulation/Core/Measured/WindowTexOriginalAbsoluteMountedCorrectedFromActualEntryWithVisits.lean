module

public import WindowTexOriginalAbsoluteMountedCorrectedFromActualEntry
public import WindowTexOriginalFixedCarrierQ50BeforeQ100WithVisits
public import WindowUnaryLiteralT5FirstCorrectedExitPrefixVisits
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The physical entered child performs the original count/stripe/short
author and actual corrected trims on one mounted 116-wide table.
The temporary 102 view below is only the proof projection of the
conservative prefix from its original physical call pose. -/
theorem texOriginalAbsoluteMountedCorrectedFromActualEntryWithVisits {n a b pa pb aRaw bRaw : Nat}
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
    ∃ first, q50<first ∧
      first≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
        extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
      (∀ t,0<t → t<first →
        (R (start+t)).state≠phaseSpliceNewMode n (114 : Fin 116) ∧
        (R (start+t)).state≠phaseSpliceNewMode n (115 : Fin 116)) ∧
      let z := R (start+first)
      z.state=phaseSpliceNewMode n (if e=0 then 115 else 114) ∧
      z.headA=c.headA ∧ z.headB=c.headB ∧
      literalShortExtent F z.headB z.tapeB e ∧ unaryCountHeader U z.tapeB z.headB s ∧
      unaryLiveCount (unaryHalfOldLive U z.tapeB z.headB) s=0 ∧
      (∀ t≤first,ownsA (R (start+t)).headA ∧ ownsB (R (start+t)).headB) := by
  intro Bank tail T5 Child T R c L q50 e atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant
  let frame := phaseSpliceView gate c
  let shadow := phaseSpliceOldCfg 102 frame
  let see := run (phaseSpliceTable old T5 gate (0 : Fin 102)) shadow
  let x := run T5 (phaseSpliceView (0 : Fin 102) c) q50
  obtain ⟨_,_,q50Mode,q50A,q50B,_,shelf,_,kept,progress,quiet,earlyVisits⟩ :=
    texOriginalFixedCarrierQ50BeforeQ100WithVisits V C D F aPaintMatches bPaintMatches countFields ab ba banks
      old gate tail shadow 0 s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      countLow countHigh rfl header frameA frameB countGrant stripeGrant shelfGrant
  have live : 0<q50 := by
    change 0 < (unaryCountCompleteAt s+L+L+L+L+1)+2*s
    exact Nat.add_pos_left (Nat.succ_pos _) _
  have related : see q50=phaseSpliceNewCfg n x := by
    obtain ⟨_,post⟩ := runPhaseSpliceAtFirst old T5 gate (0 : Fin 102) frame 0 rfl
      (fun t ht => (Nat.not_lt_zero t ht).elim)
    have localCfg : phaseSpliceView (0 : Fin 102) (run old frame 0)=phaseSpliceView (0 : Fin 102) c := rfl
    have eq := post (q50-1)
    rw [Nat.zero_add,localCfg,show q50-1+1=q50 by omega] at eq
    exact eq
  have gate50 : (see q50).state=phaseSpliceNewMode n (unaryBReturnShortNewMode (21 : Fin 73)) := by
    simpa only [Nat.zero_add] using q50Mode
  have mode : x.state=50 := by
    rw [related] at gate50
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val gate50))
  have headA : x.headA=c.headA := by
    have old : (see (0+q50)).headA=(see 0).headA := q50A
    have zeroHead : (see 0).headA=c.headA := rfl
    rw [Nat.zero_add,zeroHead,related] at old
    exact old
  have headB : x.headB=c.headB := by
    have old : (see (0+q50)).headB=(see 0).headB := q50B
    have zeroHead : (see 0).headB=c.headB := rfl
    rw [Nat.zero_add,zeroHead,related] at old
    exact old
  have short : literalShortExtent F x.headB x.tapeB s := by
    rw [headB]
    intro i hi
    have read := shelf i hi
    change shelfLease (unaryCountAddress c.headB i) ∧
      F.live ((see (0+q50)).tapeB (unaryCountAddress c.headB i))=true ∧
      F.first ((see (0+q50)).tapeB (unaryCountAddress c.headB i))=decide (i=0) ∧
      F.last ((see (0+q50)).tapeB (unaryCountAddress c.headB i))=decide (i+1=s) at read
    rw [Nat.zero_add,related] at read
    exact read.2
  have sameHeader : unaryCountHeader U x.tapeB x.headB s := by
    rw [headB]
    change unaryCountHeader U (see (0+q50)).tapeB c.headB s at kept
    rw [Nat.zero_add,related] at kept
    exact kept
  have sameProgress : unaryCountProgress U x.tapeB x.headB s s := by
    rw [headB]
    change unaryCountProgress U (see (0+q50)).tapeB c.headB s s at progress
    rw [Nat.zero_add,related] at progress
    exact progress
  have bound (i : Nat) (hi : i<s) : i<L := by
    have hs : s≤2^s := Nat.lt_two_pow_self.le
    exact Nat.lt_of_lt_of_le hi hs
  have a0 : ownsA x.headA := by
    rw [headA]
    simpa [unaryCountAddress] using (frameA 0 (Nat.two_pow_pos s)).1
  have bRead (i : Nat) (hi : i<s) : ownsB (unaryCountAddress x.headB i) := by
    rw [headB]
    exact (frameB i (bound i hi)).1
  have bWrite (i : Nat) (hi : i<s) : scratchB (unaryCountAddress x.headB i) := by
    rw [headB]
    exact trimGrant i hi
  obtain ⟨first,after,byClock,earlier,zMode,zA,zB,_,zShort,zHeader,zZero⟩ :=
    texOriginalAbsoluteMountedCorrectedFromActualQ50 F hold old gate Bank seed start q50 s positive
      ownsA ownsB scratchB atGate (fun t ht => quiet t (Nat.le_of_lt ht)) mode sameHeader short
      sameProgress a0 bRead bWrite
  refine ⟨first,after,byClock,earlier,zMode,zA.trans headA,zB.trans headB,zShort,zHeader,zZero,?_⟩
  let c102:=phaseSpliceView (0:Fin 102) c
  let Z:=run Child (literalFinalPrefixCfg c102)
  have append (i j : Nat) : R (i+j)=run T (R i) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step T (R (i+j))=step T (run T (R i) j)
      rw [ih]
  have gateEq : c=phaseSpliceOldCfg 116 frame := by
    change c=⟨phaseSpliceOldMode 116 gate,c.tapeA,c.tapeB,c.headA,c.headB⟩
    exact congrArg (fun q=> (⟨q,c.tapeA,c.tapeB,c.headA,c.headB⟩ : Configuration (n+116) a b)) atGate
  have localSeed : phaseSpliceView (0:Fin 116) frame=literalFinalPrefixCfg c102 := rfl
  obtain ⟨_,splice⟩ := runPhaseSpliceAtFirst old Child gate (0:Fin 116) frame 0 rfl
    (fun i hi=>(Nat.not_lt_zero i hi).elim)
  have mounted (t : Nat) (pos : 0<t) : R (start+t)=phaseSpliceNewCfg n (Z t) := by
    rw [append,show R start=c from rfl,gateEq]
    let j:=t-1
    have eq : j+1=t := by dsimp [j]; omega
    have h:=splice j
    have zero : run old frame 0=frame := rfl
    rw [Nat.zero_add,zero,localSeed,eq] at h
    exact h
  have localEarlier : ∀ t<first,(Z t).state≠114 ∧ (Z t).state≠115 := by
    intro t ht
    by_cases zero : t=0
    · subst t
      change (0:Fin 116)≠114 ∧ (0:Fin 116)≠115
      decide
    · have h:=earlier t (Nat.pos_of_ne_zero zero) ht
      change (R (start+t)).state≠phaseSpliceNewMode n (114:Fin 116) ∧
        (R (start+t)).state≠phaseSpliceNewMode n (115:Fin 116) at h
      rw [mounted t (Nat.pos_of_ne_zero zero)] at h
      constructor
      · intro bad
        exact h.1 (congrArg (phaseSpliceNewMode n) bad)
      · intro bad
        exact h.2 (congrArg (phaseSpliceNewMode n) bad)
  have prefixEq (t : Nat) (ht : t≤q50) : Z t=literalFinalPrefixCfg (run T5 c102 t) :=
    texOriginalCorrectingQ100PreservesPaidOldPrefix T5 (literalExtraTrimTable F) c102 q50
      (fun j hj=>quiet j (Nat.le_of_lt hj)) t ht
  have liveCount : unaryLiveCount (unaryHalfOldLive U x.tapeB x.headB) s=s :=
    texOriginalQ50ConsumedProgressGivesLiveCount U x.tapeB x.headB s sameProgress
  have lateVisits := literalT5FirstCorrectedExitPrefixVisits F hold Bank c102 q50 s positive ownsA ownsB scratchB
    mode sameHeader short liveCount a0 bRead bWrite first localEarlier
  intro t ht
  by_cases zero : t=0
  · subst t
    have aa : ownsA c.headA := by simpa [unaryCountAddress] using (frameA 0 (Nat.two_pow_pos s)).1
    have bb : ownsB c.headB := by simpa [unaryCountAddress] using (frameB 0 (Nat.two_pow_pos s)).1
    simpa only [Nat.add_zero] using And.intro aa bb
  · rw [mounted t (Nat.pos_of_ne_zero zero)]
    by_cases earlyDate : t≤q50
    · rw [prefixEq t earlyDate]
      exact earlyVisits t earlyDate
    · exact lateVisits t (by omega) ht

end TwoTapes.Physical.Preparation
