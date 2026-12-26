module
public import WindowTexActualReachedZeroAllPaidPrefixesMaterial
public import WindowTexActualWrappedFrameReturnMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual local I4 unit branch: every paid prefix of its own
13-clock execution stays on the A home and within the literal five
B columns, keeps all of the physical A tape, and has not reached
the original same-frame returned control before the thirteenth
tick. These facts are derived from the complete actual clock
classification, not assumed as conditions on the Work. -/
theorem texActualReachedZeroPrefixFenceFirstnessMaterial
    {q u a b v k g : Nat}
    (T : Table q a b) (zero returned : Fin q) (highA : Fin a→Bool)
    (E : TexUnitRecordState b ≃ Fin u) (symbol : Fin b→Fin k→Fin g)
    (putRecord : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b)
    (dummy : TexUnitExternalCommand k g)
    (old : OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (virtualNext : Fin v→OriginalPaperParallelAction k (Fin g)→(Fin 5→Fin b)→Fin v)
    (returnMode : Fin v→Fin u) (c : Configuration q a b) (gate : c.state=zero)
    (high : highA (c.tapeA c.headA)=true)
    (initial : Fin 5→Fin b) (ctrl : Fin v) (cmd : OriginalPaperParallelAction k (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (credit : cursor≤ordinal+1) (fresh : source cursor=some cmd) (distinct : zero≠returned) :
    let launch:=texUnitReadMode E 0 initial
    let base:=texUnitOriginalPreProgramReturn E symbol putRecord old virtualNext returnMode
    let bank:=texUnitMountedPreProgram E symbol putRecord dummy base
    let P:=texUnitSplitOriginalProgram T zero returned launch highA bank
    let seed : Configuration u a b:=⟨launch,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let command:=fun (_ : Fin k→Fin g) j=>((cmd j).1,texUnitMotionFromOriginal (cmd j).2)
    let R:=run (texUnitFiveRecordTable E symbol putRecord command) seed
    let words:=fun i : Fin 5=>c.tapeB (c.headB+Int.ofNat i.val)
    let v':=virtualNext ctrl cmd words
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))
    let _Report:=TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)
    let start : State:=⟨texTwoTapeOriginalConfig c (.working (.inl (c.state,ctrl))) ordinal coin,cursor,latch⟩
    let _readAt:=fun n : Nat=>
      (⟨texTwoTapeOriginalConfig (R n) (.working (if n=5 then .inr (.inr (.reportDue (R n).state ctrl))
        else .inr (.inl ((R n).state,ctrl)))) ordinal coin,cursor,latch⟩ : State)
    let _reportAt : State:=⟨texTwoTapeOriginalConfig (R 5) (.inputReady (.inr (.inr (.commandDue (R 5).state ctrl))))
      (ordinal+1) 0,cursor,latch⟩
    let _writeAt:=fun n : Nat=>
      (⟨texTwoTapeOriginalConfig (R (5+n)) (.working (if 5+n=10 then .inl (returned,v')
        else .inr (.inr (.writing (R (5+n)).state ctrl cmd)))) (ordinal+1) 0,
        cursor+1,some ⟨cursor,cmd⟩⟩ : State)
    let good:=fun z : State=>
      z.work.header.heads 0=c.headA ∧ c.headB≤z.work.header.heads 1 ∧
      z.work.header.heads 1≤c.headB+4 ∧
      ∀ j : Int,z.work.tape (0,j)=some (.inl (c.tapeA j))
    ∀ t≤13, ∀ z rs, texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
      good z ∧ (t<13 → ¬TexActualWrappedFrameAtReturned returned c.headA c.headB z) := by
  intro launch base bank P seed command R words v' State Report start readAt reportAt writeAt good t ht z rs reached
  have replay:=texUnitFiveRecordReplay E symbol putRecord command seed initial (show seed.state=texUnitReadMode E 0 initial from rfl)
  have all:=texActualReachedZeroAllPaidPrefixesMaterial T zero returned highA E symbol putRecord dummy old virtualNext returnMode
    c gate high initial ctrl cmd source coins ordinal coin cursor latch credit fresh t ht
  obtain ⟨w,wr,actual,which⟩:=all
  have same : z=w := congrArg Prod.fst (Option.some.inj (reached.symm.trans actual))
  rw [same]
  have configGood (cfg : Configuration u a b)
      (phase : OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (ord co cur : Nat) (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (atA : cfg.headA=c.headA) (bLo : c.headB≤cfg.headB) (bHi : cfg.headB≤c.headB+4)
      (tapeA : cfg.tapeA=c.tapeA) :
      good (⟨texTwoTapeOriginalConfig cfg phase ord co,cur,lat⟩ : State) := by
    change cfg.headA=c.headA ∧ c.headB≤cfg.headB ∧ cfg.headB≤c.headB+4 ∧
      ∀ j : Int, (some (Sum.inl (cfg.tapeA j)) : Option (TexTwoTapeOriginalWord a b))=some (.inl (c.tapeA j))
    refine ⟨atA,bLo,bHi,?_⟩
    intro j
    rw [tapeA]
  have readGood : ∀ n≤5,good (readAt n) := by
    intro n hn
    have config:=replay.1 n hn
    have atA:=congrArg (fun x : Configuration u a b=>x.headA) config
    have atB:=congrArg (fun x : Configuration u a b=>x.headB) config
    have tapeA:=congrArg (fun x : Configuration u a b=>x.tapeA) config
    change (R n).headB=c.headB+Int.ofNat (min n 4) at atB
    have lo : 0≤Int.ofNat (min n 4) := Int.natCast_nonneg _
    have hi : Int.ofNat (min n 4)≤(4 : Int) := Int.ofNat_le.mpr (Nat.min_le_right n 4)
    have bLo : c.headB≤(R n).headB := by rw [atB]; omega
    have bHi : (R n).headB≤c.headB+4 := by rw [atB]; omega
    exact configGood (R n) (.working (if n=5 then .inr (.inr (.reportDue (R n).state ctrl))
      else .inr (.inl ((R n).state,ctrl)))) ordinal coin cursor latch atA bLo bHi tapeA
  have writeGood : ∀ n≤5,good (writeAt n) := by
    intro n hn
    have config:=replay.2.1 n hn
    have atA:=congrArg (fun x : Configuration u a b=>x.headA) config
    have atB:=congrArg (fun x : Configuration u a b=>x.headB) config
    have tapeA:=congrArg (fun x : Configuration u a b=>x.tapeA) config
    change (R (5+n)).headB=c.headB+Int.ofNat (4-n) at atB
    have lo : 0≤Int.ofNat (4-n) := Int.natCast_nonneg _
    have hi : Int.ofNat (4-n)≤(4 : Int) := Int.ofNat_le.mpr (Nat.sub_le 4 n)
    have bLo : c.headB≤(R (5+n)).headB := by rw [atB]; omega
    have bHi : (R (5+n)).headB≤c.headB+4 := by rw [atB]; omega
    exact configGood (R (5+n)) (.working (if 5+n=10 then .inl (returned,v')
      else .inr (.inr (.writing (R (5+n)).state ctrl cmd)))) (ordinal+1) 0 (cursor+1) (some ⟨cursor,cmd⟩)
      atA bLo bHi tapeA
  rcases which with initialClock | reading | reporting | writing
  · obtain ⟨_clock,atStart,_rows⟩:=initialClock
    rw [atStart]
    refine ⟨?_,?_⟩
    · change c.headA=c.headA ∧ c.headB≤c.headB ∧ c.headB≤c.headB+4 ∧
        ∀ j : Int,(some (Sum.inl (c.tapeA j)) : Option (TexTwoTapeOriginalWord a b))=some (.inl (c.tapeA j))
      exact ⟨rfl,Int.le_refl _,by omega,fun _=>rfl⟩
    · intro _ bad
      obtain ⟨⟨other,h⟩,_,_⟩:=bad
      change (.working (.inl (c.state,ctrl)) : OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))=
        .working (.inl (returned,other)) at h
      have state:=congrArg Prod.fst (Sum.inl.inj (OriginalPaperPreDriverPhase.working.inj h))
      exact distinct (gate.symm.trans state)
  · obtain ⟨n,hn,_clock,atRead,_rows⟩:=reading
    rw [atRead]
    refine ⟨readGood n hn,?_⟩
    intro _ bad
    obtain ⟨⟨other,h⟩,_,_⟩:=bad
    change (.working (if n=5 then .inr (.inr (.reportDue (R n).state ctrl))
      else .inr (.inl ((R n).state,ctrl))) : OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))=
      .working (.inl (returned,other)) at h
    by_cases last : n=5
    · rw [ite_eq_left last] at h
      cases OriginalPaperPreDriverPhase.working.inj h
    · rw [ite_eq_right last] at h
      cases OriginalPaperPreDriverPhase.working.inj h
  · obtain ⟨_clock,atReport,_rows⟩:=reporting
    rw [atReport]
    refine ⟨readGood 5 (by decide),?_⟩
    intro _ bad
    obtain ⟨⟨other,h⟩,_,_⟩:=bad
    change (.inputReady (.inr (.inr (.commandDue (R 5).state ctrl))) :
      OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))=.working (.inl (returned,other)) at h
    cases h
  · obtain ⟨n,hn,clock,atWrite,_rows⟩:=writing
    rw [atWrite]
    refine ⟨writeGood n hn,?_⟩
    intro early bad
    obtain ⟨⟨other,h⟩,_,_⟩:=bad
    have notLast : 5+n≠10 := by omega
    change (.working (if 5+n=10 then .inl (returned,v')
      else .inr (.inr (.writing (R (5+n)).state ctrl cmd))) :
      OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))=.working (.inl (returned,other)) at h
    rw [ite_eq_right notLast] at h
    cases OriginalPaperPreDriverPhase.working.inj h

end TwoTapes.Physical.Preparation
