module
public import WindowTexActualFirstAcquiredSlicesMaterial
public import WindowTexActualSelectedCompleteFixedFirstCallerRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The same selected acquired strict child returns to the actual saved code1 reset.
The measured child preserved the entire physical B exterior below Bc, including
both the authored caller and the original short ruler. This proof uses the existing
child receipt and the two exact paid caller rows. -/
theorem texActualFirstAcquiredCallerResetSeedMaterial
    {q u v a b k g:Nat}{OA:Type}
    (S:Table q a b) (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (read:Fin b→Fin k→Fin g) (marked:Fin b→Fin k→Bool)
    (permanentA:Option (TexTwoTapeOriginalWord a b)→OA)
    (returned peek reset:Fin q) (code:Fin b→Fin 4) (short:Fin b→Fin 4)
    (retRow:∀ x y,S returned x y=⟨peek,x,y,.stay,.left⟩)
    (peekRow:∀ x y,code y=1 → S peek x y=⟨reset,x,y,.stay,.right⟩)
    (Aj Bc B0:Int) (exponent K SB prePaid paid resetPaid:Nat)
    (parent child finish:Configuration q a b) (ctrl virt:Fin v)
    (ordinal coin cursor ord co cur:Nat) (latch lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (logical out:TexActualVirtualRecordMaterial k g)
    (rows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (ownsA ownsB:Int→Prop)
    (acquired:TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA Aj Bc exponent K SB prePaid paid resetPaid
      parent child finish ctrl virt ordinal coin cursor ord co cur latch lat logical out rows ownsA ownsB)
    (ret:finish.state=returned) (_atB:finish.headB=Bc)
    (authored:code (child.tapeB (Bc-1))=1)
    (below:∀ i<2^exponent,B0+Int.ofNat i<Bc)
    (childShort:∀ i<2^exponent,let bits:=short (child.tapeB (B0+Int.ofNat i))
      rulerLowBit bits=decide (i=0)∧rulerHighBit bits=decide (i+1=2^exponent)) :
    let resumed:=run S finish 2
    resumed.state=reset ∧ resumed.headA=Aj ∧ resumed.headB=Bc ∧
    (∀ i<2^exponent,let bits:=short (resumed.tapeB (B0+Int.ofNat i))
      rulerLowBit bits=decide (i=0)∧rulerHighBit bits=decide (i+1=2^exponent)) := by
  intro resumed
  obtain ⟨_,_,_,slices⟩:=acquired
  obtain ⟨childWork,_caller,_resetWork,_childExit,_strictExit,one,two,_joined,_owner,_rect,rawPrefix⟩:=slices
  have exterior (z:Int)(hz:z<Bc):finish.tapeB z=child.tapeB z := by
    have held:=((rawPrefix paid le_rfl _ _ childWork).2.1 z (Or.inl hz))
    change some (Sum.inr (finish.tapeB z) : TexTwoTapeOriginalWord a b)=some (Sum.inr (child.tapeB z) : TexTwoTapeOriginalWord a b) at held
    exact Sum.inr.inj (Option.some.inj held)
  have caller : code (finish.tapeB (Bc-1))=1 := by
    rw [exterior _ (by omega)]
    exact authored
  have firstMode : (run S finish 1).state=peek := by
    change (step S finish).state=peek
    unfold step
    dsimp only
    rw [ret,retRow]
  have firstExact : run S finish 1=⟨peek,finish.tapeA,finish.tapeB,Aj,Bc-1⟩ := by
    rw [←firstMode]
    exact one
  have secondMode : resumed.state=reset := by
    change (step S (run S finish 1)).state=reset
    rw [firstExact]
    unfold step
    dsimp only
    rw [peekRow _ _ caller]
  have twoB : resumed.tapeB=finish.tapeB := by
    have eq:=congrArg (fun c:Configuration q a b=>c.tapeB) two
    exact eq
  have twoA : resumed.headA=Aj := by
    have eq:=congrArg (fun c:Configuration q a b=>c.headA) two
    exact eq
  have twoHeadB : resumed.headB=Bc := by
    have eq:=congrArg (fun c:Configuration q a b=>c.headB) two
    exact eq
  refine ⟨secondMode,twoA,twoHeadB,?_⟩
  intro i hi
  rw [twoB,exterior _ (below i hi)]
  exact childShort i hi

end TwoTapes.Physical.Preparation
