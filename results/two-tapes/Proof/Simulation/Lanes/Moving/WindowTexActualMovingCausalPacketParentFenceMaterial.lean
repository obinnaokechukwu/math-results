module
public import WindowTexActualMovingCausalPrefixPacketMaterial
public import WindowTexActualWrappedFrameReturnMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The three already attained phases of the same moving child remain
in the parent frame.  The first caller row is retained from its actual
measured receipt, not inferred from the two-row endpoint equality.
All earlier parent B words are preserved literally. -/
theorem texActualMovingCausalPacketParentFenceMaterial {q u v A B k g:Nat}{OA C V:Type}
    (S:Table q A B)
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord A B) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (epochStart price parentRow slots j e K SB:Nat) (Aj W Bc:Int)
    (read:Fin B → Fin k → Fin g) (marked:Fin B → Fin k → Bool)
    (permanentA:Option (TexTwoTapeOriginalWord A B) → OA)
    (preObserver:Fin A → C) (returnObserver:Fin A → V)
    (ownsA ownsB:Int → Prop)
    (x:Configuration q A B) (ctrl:Fin v) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (logical:TexActualVirtualRecordMaterial k g)
    (pack:TexActualMovingCausalPrefixPacketMaterial S P source coins epochStart price parentRow slots j e K SB Aj W Bc
      read marked permanentA preObserver returnObserver ownsA ownsB x ctrl ordinal coin cursor latch logical)
    (returned peek:Fin q) (A1 Bp:Int) (L s:Nat)
    (token first last:Fin B → Bool)
    (origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction k (Fin g)))
    (insideA:∀ z,ownsA z → A1≤z ∧ z<A1+Int.ofNat (K*L))
    (insideB:∀ z,ownsB z → Bp≤z ∧ z<Bp+Int.ofNat (SB*L))
    (headerBelow:∀ i<s,Bp+Int.ofNat i<W)
    (parentBelow:Bp<W) (childBelow:W≤Bc) (callerAbove:Bp<Bc-1)
    (callerOne:run S pack.finish 1=⟨peek,pack.finish.tapeA,pack.finish.tapeB,Aj,Bc-1⟩)
    (preFactor:∀ x y,preObserver x=preObserver y → permanentA (some (.inl x))=permanentA (some (.inl y)))
    (returnFactor:∀ x y,returnObserver x=returnObserver y → permanentA (some (.inl x))=permanentA (some (.inl y))):
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let start:=texActualNonrootPhysicalWrap (u:=u) x ctrl ordinal coin cursor latch
    let child:=texActualNonrootPhysicalWrap (u:=u) pack.child ctrl ordinal coin cursor latch
    let resumed:=texActualNonrootPhysicalWrap (u:=u) pack.resumed pack.virt pack.ord pack.co pack.cur pack.lat
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inr y)=>some (token y,first y,last y)
      | _=>none
    let fence:=fun z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction k (Fin g))=>
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
        A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
        Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*L)) ∧
      (∀ i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) ∧
      (∀ i,permanentA (z.work.tape (0,i))=permanentA (origin.work.tape (0,i)))
    let proper:=TexActualWrappedFrameAtReturned returned A1 Bp
    (∀ i<s,headerObserve (start.work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) →
    (∀ i,permanentA (start.work.tape (0,i))=permanentA (origin.work.tape (0,i))) →
    (∀ t≤pack.prePaid,∀ z rs,Work t start=some (z,rs) → fence z ∧ ¬proper z ∧
      ∀ i,i<W → z.work.tape (1,i)=start.work.tape (1,i)) ∧
    (∀ t≤pack.childPaid+2,∀ z rs,Work t child=some (z,rs) → fence z ∧ ¬proper z ∧
      ∀ i,i<W → z.work.tape (1,i)=start.work.tape (1,i)) ∧
    (∀ t≤pack.returnPaid,∀ z rs,Work t resumed=some (z,rs) → fence z ∧ ¬proper z ∧
      ∀ i,i<W → z.work.tape (1,i)=start.work.tape (1,i)) :=by
  intro Work start child resumed headerObserve fence proper headerAt permanentAt
  have ownedFence (z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction k (Fin g)))
      (own:ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))
      (lower:Bp<z.work.header.heads 1)
      (raw:∀ i,i<W → z.work.tape (1,i)=start.work.tape (1,i))
      (per:∀ i,permanentA (z.work.tape (0,i))=permanentA (start.work.tape (0,i))):
      fence z ∧ ¬proper z ∧ ∀ i,i<W → z.work.tape (1,i)=start.work.tape (1,i) :=by
    have ra:=insideA _ own.1
    have rb:=insideB _ own.2
    refine ⟨⟨⟨own,ra.1,ra.2,rb.1,rb.2⟩,?_,?_⟩,?_,raw⟩
    · intro i hi
      exact (congrArg headerObserve (raw _ (headerBelow i hi))).trans (headerAt i hi)
    · intro i
      exact (per i).trans (permanentAt i)
    · intro h
      exact (ne_of_gt lower) h.2.2
  have preRaw (i:Int)(hi:i<W):child.work.tape (1,i)=start.work.tape (1,i):=by
    change some (Sum.inr (pack.child.tapeB i) : TexTwoTapeOriginalWord A B)=some (Sum.inr (x.tapeB i) : TexTwoTapeOriginalWord A B)
    rw [pack.childEq,pack.preExterior _ le_rfl i hi]
  have prePerm (i:Int):permanentA (child.work.tape (0,i))=permanentA (start.work.tape (0,i)):=by
    change permanentA (some (.inl (pack.child.tapeA i)))=permanentA (some (.inl (x.tapeA i)))
    rw [pack.childEq]
    exact preFactor _ _ (pack.preProtected _ le_rfl i)
  have preAll (t:Nat)(ht:t≤pack.prePaid) (z rs) (actual:Work t start=some (z,rs)):
      fence z ∧ ¬proper z ∧ ∀ i,i<W → z.work.tape (1,i)=start.work.tape (1,i) :=by
    have same:texActualNonrootPhysicalWrap (u:=u) (run S x t) ctrl ordinal coin cursor latch=z:=
      congrArg Prod.fst (Option.some.inj ((pack.preWork t ht).symm.trans actual))
    rw [←same]
    apply ownedFence
    · exact pack.preVisits t ht
    · exact parentBelow.trans_le (pack.preLower t ht)
    · intro i hi
      exact congrArg (fun w:Fin B=>some (Sum.inr w : TexTwoTapeOriginalWord A B)) (pack.preExterior t ht i hi)
    · intro i
      exact preFactor _ _ (pack.preProtected t ht i)
  have strictRelative (t:Nat)(ht:t≤pack.childPaid+2) (z rs) (actual:Work t child=some (z,rs)):
      Bp<z.work.header.heads 1 ∧
      (∀ i,i<W → z.work.tape (1,i)=child.work.tape (1,i)) ∧
      (∀ i,permanentA (z.work.tape (0,i))=permanentA (child.work.tape (0,i))) :=by
    by_cases h:t≤pack.childPaid
    · have rect:=pack.strictRect t h z rs actual
      have held:=pack.strictExterior t h z rs actual
      exact ⟨parentBelow.trans_le (childBelow.trans rect.2.2.1),
        fun i hi=>held.2.1 i (Or.inl (hi.trans_le childBelow)),held.2.2⟩
    · let d:=t-pack.childPaid
      have hpos:0<d:=by dsimp [d]; omega
      have hcap:d≤2:=by dsimp [d]; omega
      have date:pack.childPaid+d=t:=by dsimp [d]; omega
      have reached:=pack.callerCombined d hcap
      rw [date] at reached
      have same:texActualNonrootPhysicalWrap (u:=u) (run S pack.finish d) pack.virt pack.ord pack.co pack.cur pack.lat=z:=
        congrArg Prod.fst (Option.some.inj (reached.symm.trans actual))
      have held:=pack.strictExterior pack.childPaid le_rfl
        (texActualNonrootPhysicalWrap (u:=u) pack.finish pack.virt pack.ord pack.co pack.cur pack.lat)
        pack.rows pack.strictWork
      rw [←same]
      have cases:d=1∨d=2:=by omega
      rcases cases with one|two
      · rw [one,callerOne]
        exact ⟨callerAbove,fun i hi=>held.2.1 i (Or.inl (hi.trans_le childBelow)),held.2.2⟩
      · rw [two,←pack.resumedEq]
        refine ⟨?_,?_,?_⟩
        · change Bp<pack.resumed.headB
          rw [pack.callerHomes.2]
          omega
        · intro i hi
          change some (Sum.inr (pack.resumed.tapeB i) : TexTwoTapeOriginalWord A B)=_
          rw [pack.callerEchoB]
          exact held.2.1 i (Or.inl (hi.trans_le childBelow))
        · intro i
          change permanentA (some (.inl (pack.resumed.tapeA i)))=_
          rw [pack.callerEchoA]
          exact held.2.2 i
  have strictAll (t:Nat)(ht:t≤pack.childPaid+2) (z rs) (actual:Work t child=some (z,rs)):
      fence z ∧ ¬proper z ∧ ∀ i,i<W → z.work.tape (1,i)=start.work.tape (1,i) :=by
    have h:=strictRelative t ht z rs actual
    exact ownedFence z (pack.strictVisits t ht z rs actual) h.1
      (fun i hi=>(h.2.1 i hi).trans (preRaw i hi)) (fun i=>(h.2.2 i).trans (prePerm i))
  have resumedHeld:=pack.callerCombined 2 le_rfl
  rw [←pack.resumedEq] at resumedHeld
  have returnedFields:=strictRelative (pack.childPaid+2) le_rfl resumed _ resumedHeld
  have returnAll (t:Nat)(ht:t≤pack.returnPaid) (z rs) (actual:Work t resumed=some (z,rs)):
      fence z ∧ ¬proper z ∧ ∀ i,i<W → z.work.tape (1,i)=start.work.tape (1,i) :=by
    have same:texActualNonrootPhysicalWrap (u:=u) (run S pack.resumed t) pack.virt pack.ord pack.co pack.cur pack.lat=z:=
      congrArg Prod.fst (Option.some.inj ((pack.returnWork t ht).symm.trans actual))
    rw [←same]
    apply ownedFence
    · exact pack.returnVisits t ht
    · exact parentBelow.trans_le (pack.returnLower t ht)
    · intro i hi
      exact (congrArg (fun w:Fin B=>some (Sum.inr w : TexTwoTapeOriginalWord A B)) (pack.returnExterior t ht i hi)).trans ((returnedFields.2.1 i hi).trans (preRaw i hi))
    · intro i
      exact (returnFactor _ _ (pack.returnProtected t ht i)).trans ((returnedFields.2.2 i).trans (prePerm i))
  exact ⟨preAll,strictAll,returnAll⟩

end TwoTapes.Physical.Preparation
