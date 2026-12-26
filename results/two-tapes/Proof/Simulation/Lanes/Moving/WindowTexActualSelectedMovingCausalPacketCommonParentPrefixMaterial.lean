module
public import WindowTexActualMovingCausalPacketParentFenceMaterial
public import WindowTexActualSelectedMovingCausalPermanentFactorsMaterial
public import WindowTexActualRunWorkPrefixJoinMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Specialize the actual attained moving packet to the original parent's
enlarged physical rectangle.  Its caller row is the same measured
code-two row emitted by the selected earned receipt.  The three
chronological pieces retain their literal Work and joint parent
fence, avoidance, and raw stationary-prefix custody.  No new packet,
child, report list, or future computation is selected here. -/
theorem texActualSelectedMovingCausalPacketCommonParentPrefixMaterial
    {q u v a b p h k g:Nat}
    (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p)
    (S:Table q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (epochStart price parentRow slots j K s:Nat) (A1 Bp:Int)
    (read:Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b) → Fin k → Fin g)
    (marked:Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b) → Fin k → Bool)
    (token first last:Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b) → Bool)
    (ownsA ownsB:Int → Prop)
    (x:Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (ctrl:Fin v) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (logical:TexActualVirtualRecordMaterial k g)
    (returned peek:Fin q)
    (origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
      (OriginalPaperParallelAction k (Fin g))):
    let A:=TexActualSuccessShiftA p a
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let blocks:=k+10
    let SB:=blocks+15
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Aj:=A1+Int.ofNat (j*(K*m))
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let Bc:=W+Int.ofNat ((blocks+2)*m)
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x)
      | _=>none
    let preObserver:=texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp
    let returnObserver:=fun w:Fin A=>consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    ∀ pack:TexActualMovingCausalPrefixPacketMaterial S P source coins epochStart price parentRow slots j e K SB Aj W Bc
      read marked permanentA preObserver returnObserver ownsA ownsB x ctrl ordinal coin cursor latch logical,
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let start:=texActualNonrootPhysicalWrap (u:=u) x ctrl ordinal coin cursor latch
    let child:=texActualNonrootPhysicalWrap (u:=u) pack.child ctrl ordinal coin cursor latch
    let resumed:=texActualNonrootPhysicalWrap (u:=u) pack.resumed pack.virt pack.ord pack.co pack.cur pack.lat
    let out:=texActualNonrootPhysicalWrap (u:=u) pack.out pack.virt pack.ord pack.co pack.cur pack.lat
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
    let good:=fun z=>fence z ∧ ¬proper z ∧ ∀ i,i<W → z.work.tape (1,i)=start.work.tape (1,i)
    let preRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k → Fin g) (run S x) cursor ordinal 0 pack.prePaid
    let callerRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k → Fin g) (run S pack.finish) pack.cur pack.ord 0 2
    let returnRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k → Fin g) (run S pack.resumed) pack.cur pack.ord 0 pack.returnPaid
    let paid:=pack.prePaid+(pack.childPaid+2)+pack.returnPaid
    run S pack.finish 1=⟨peek,pack.finish.tapeA,pack.finish.tapeB,Aj,Bc-1⟩ →
    (∀ z,ownsA z → A1≤z∧z<A1+Int.ofNat (K*L)) →
    (∀ z,ownsB z → Bp≤z∧z<Bp+Int.ofNat (SB*L)) →
    (∀ i<s,headerObserve (start.work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) →
    (∀ i,permanentA (start.work.tape (0,i))=permanentA (origin.work.tape (0,i))) →
    (∀ t≤pack.prePaid,∀ z rs,Work t start=some (z,rs) → good z) ∧
    (∀ t≤pack.childPaid+2,∀ z rs,Work t child=some (z,rs) → good z) ∧
    (∀ t≤pack.returnPaid,∀ z rs,Work t resumed=some (z,rs) → good z) ∧
    Work paid start=some (out,(preRows++(pack.rows++callerRows))++returnRows) ∧
    (∀ t≤paid,∀ z rs,Work t start=some (z,rs) → good z) ∧
    (∀ i≤4*L,pack.out.tapeB (Bp+Int.ofNat s+Int.ofNat i)=x.tapeB (Bp+Int.ofNat s+Int.ofNat i)) :=by
  intro A B blocks SB L e m Aj W Bc permanentA preObserver returnObserver pack Work start child resumed out headerObserve fence proper good
    preRows callerRows returnRows paid callerOne insideA insideB headerAt permanentAt
  have lengthPos:0<L:=Nat.two_pow_pos s
  have hs:0≤Int.ofNat s:=Int.natCast_nonneg _
  have widthNat:(1:Nat)<4*L+1:=by omega
  have widthPos:Int.ofNat 1<Int.ofNat (4*L+1):=Int.ofNat_lt.mpr widthNat
  change 1<Int.ofNat (4*L+1) at widthPos
  have hc:0≤Int.ofNat ((blocks+2)*m):=Int.natCast_nonneg _
  have parentBelow:Bp<W:=by
    dsimp only [W]
    omega
  have childBelow:W≤Bc:=by
    dsimp only [Bc]
    omega
  have callerAbove:Bp<Bc-1:=by
    dsimp only [Bc,W]
    omega
  have headerBelow (i:Nat)(hi:i<s):Bp+Int.ofNat i<W:=by
    have cast:Int.ofNat i<Int.ofNat s:=Int.ofNat_lt.mpr hi
    dsimp only [W]
    omega
  have factors:=texActualSelectedMovingCausalPermanentFactorsMaterial (b:=B) ha0 hN hw ha hA hp
  have phase:=texActualMovingCausalPacketParentFenceMaterial S P source coins epochStart price parentRow slots j e K SB Aj W Bc
    read marked permanentA preObserver returnObserver ownsA ownsB x ctrl ordinal coin cursor latch logical pack
    returned peek A1 Bp L s token first last origin insideA insideB headerBelow parentBelow childBelow callerAbove
    callerOne factors.1 factors.2 headerAt permanentAt
  have pre:Work pack.prePaid start=some (child,preRows):=by
    have h:=pack.preWork pack.prePaid le_rfl
    rw [←pack.childEq] at h
    exact h
  have strict:Work (pack.childPaid+2) child=some (resumed,pack.rows++callerRows):=by
    have h:=pack.callerCombined 2 le_rfl
    rw [←pack.resumedEq] at h
    exact h
  have body:Work pack.returnPaid resumed=some (out,returnRows):=by
    have h:=pack.returnWork pack.returnPaid le_rfl
    rw [←pack.outEq] at h
    exact h
  obtain ⟨first,firstGood⟩:=texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins pack.prePaid (pack.childPaid+2)
    start child resumed preRows (pack.rows++callerRows) good pre strict phase.1 phase.2.1
  obtain ⟨whole,wholeGood⟩:=texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins
    (pack.prePaid+(pack.childPaid+2)) pack.returnPaid start resumed out (preRows++(pack.rows++callerRows)) returnRows
    good first body firstGood phase.2.2
  refine ⟨phase.1,phase.2.1,phase.2.2,whole,wholeGood,?_⟩
  intro i hi
  have cast:Int.ofNat i≤Int.ofNat (4*L):=Int.ofNat_le.mpr hi
  have wall:Int.ofNat (4*L+1)=Int.ofNat (4*L)+1:=(Int.ofNat_add_ofNat _ _).symm
  have below:Bp+Int.ofNat s+Int.ofNat i<W:=by
    dsimp only [W]
    omega
  have rawHeld:out.work.tape (1,Bp+Int.ofNat s+Int.ofNat i)=start.work.tape (1,Bp+Int.ofNat s+Int.ofNat i):=
    (wholeGood paid le_rfl out _ whole).2.2 _ below
  change some (Sum.inr (pack.out.tapeB (Bp+Int.ofNat s+Int.ofNat i)) : TexTwoTapeOriginalWord A B)=
    some (Sum.inr (x.tapeB (Bp+Int.ofNat s+Int.ofNat i)) : TexTwoTapeOriginalWord A B) at rawHeld
  exact Sum.inr.inj (Option.some.inj rawHeld)

end TwoTapes.Physical.Preparation
