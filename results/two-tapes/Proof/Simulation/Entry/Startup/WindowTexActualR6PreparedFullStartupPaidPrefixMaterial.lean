module
public import WindowTexActualR6EpochSentinelFullStartupMountMaterial
public import WindowTexActualR6EpochSentinelPreparedDispatchMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- One actual positive prepared frame enters its chosen genuine
full startup bank in exactly one paid row, executes the real
measured full-startup prefix, and reaches the actual allocator
producer. On the same fixed split P, every paid prefix has its
actual quiet Work and exact report list, since no physical
startup mode is the actual unit zero. The only first-hit premise
is the measured local full startup (already native in selected
startup 288/314); there is no mounted global run, extra entry
tick, or supplied Work assertion. -/
theorem texActualR6PreparedFullStartupPaidPrefixMaterial {q a p b r opening closing u v k g : Nat}
    (W : TexActualR6CoreWidthsMaterial) (gr : 0<r)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Table q (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (full : Table W.startupModes (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (H : Table 3 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (direct suffix : Fin (texActualR6CoreExtraMaterial W)→Fin (2*a)→Fin (r*TexActualR6DecoderRawBMaterial p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (token : Fin (r*TexActualR6DecoderRawBMaterial p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) (r*TexActualR6DecoderRawBMaterial p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home low : Fin a→Bool)
    (wPos : 0<W.startupModes)
    (launch : Fin u) (high : Fin (2*a)→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord (2*a) (r*TexActualR6DecoderRawBMaterial p b)) (Fin g))
    (c : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
      (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (fixed : Fin v) (ordinal coin cursor cut : Nat)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (positiveToken : texPositiveChildStartInReservedB hd hr (stationarySlotOld gr (c.tapeB c.headB))=true) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let loc:=texActualR6StartupSentinelProducerLocalMaterial W
    let cm:=fun i : Fin W.startupModes=>texActualR6CoreModeMaterial q W 0 (loc i)
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let mode:=fun i : Fin W.startupModes=>lift (cm i)
    let cfg:=fun x : Configuration W.startupModes (2*a) (r*TexActualR6DecoderRawBMaterial p b)=>
      (⟨mode x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration Q (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    let prep:=texActualR6PreparedModeMaterial q W
    let ret:=texActualR6ReturnedModeMaterial q W
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    let seed : Configuration W.startupModes (2*a) (r*TexActualR6DecoderRawBMaterial p b):=
      ⟨⟨0,wPos⟩,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let P:=texUnitSplitOriginalProgram S (lift zero) (lift ret) launch high unit
    let R:=run S c
    let wrap (x : Configuration Q (2*a) (r*TexActualR6DecoderRawBMaterial p b)) :=
      texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    c.state=lift prep →
    (∀ t<cut,(run full seed t).state≠allocatorStop) →
    (run full seed cut).state=allocatorStop →
    R 1=cfg seed ∧
    (∀ t≤cut,R (t+1)=cfg (run full seed t)) ∧
    (R (cut+1)).state=Fin.castSucc prod ∧
    (∀ t≤cut+1,(R t).state≠lift zero) ∧
    (∀ t≤cut+1,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) := by
  intro E Q core loc cm lift mode cfg prep ret peek zero prod live done code S seed P R wrap atPrep earlier hit
  have dispatch:=texActualR6EpochSentinelPreparedDispatchMaterial W gr hd hr old full allocatorStop oldA H B
    ingressEntry direct suffix repaintStart movingEntry token T rootEntry home low wPos
    (c.tapeA c.headA) (c.tapeB c.headB) positiveToken
  have row : S c.state (c.tapeA c.headA) (c.tapeB c.headB)=
      ⟨mode seed.state,c.tapeA c.headA,c.tapeB c.headB,.stay,.stay⟩ := by
    rw [atPrep]
    exact dispatch.2
  have echo {n : Nat} (w : Int→Fin n) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases same:i=z <;> simp [overwrite,same]
  have first : R 1=cfg seed := by
    change step S c=_
    unfold step
    rw [row]
    change (⟨mode seed.state,overwrite c.tapeA c.headA (c.tapeA c.headA),
      overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+0,c.headB+0⟩ :
      Configuration Q (2*a) (r*TexActualR6DecoderRawBMaterial p b))=_
    rw [echo,echo,Int.add_zero,Int.add_zero]
  have mounted:=texActualR6EpochSentinelFullStartupMountMaterial W gr hd hr old full allocatorStop oldA H B
    ingressEntry direct suffix repaintStart movingEntry token T rootEntry home low
  obtain ⟨_,away,measured⟩:=mounted
  obtain ⟨actual,_early,stop⟩:=measured seed cut earlier hit
  have shift (t : Nat) : R (t+1)=run S (R 1) t := by
    induction t with
    | zero=>rfl
    | succ t ih =>
      change step S (R (t+1))=step S (run S (R 1) t)
      rw [ih]
  have runEq : ∀ t≤cut,R (t+1)=cfg (run full seed t) := by
    intro t ht
    rw [shift,first]
    exact actual t ht
  have finalMode : (R (cut+1)).state=Fin.castSucc prod := by
    rw [shift,first]
    exact stop
  have safe : ∀ t≤cut+1,(R t).state≠lift zero := by
    intro t ht
    cases t with
    | zero =>
      change c.state≠lift zero
      rw [atPrep]
      exact dispatch.1
    | succ t =>
      rw [runEq t (by omega)]
      exact away (run full seed t).state
  have work:=texActualFixedOldQuietPhysicalPrefixMaterial S (lift zero) (lift ret) launch high unit fixed c source coins
    ordinal coin cursor (cut+1) latch (fun t ht=>safe t (Nat.le_of_lt ht))
  exact ⟨first,runEq,finalMode,safe,work⟩

end TwoTapes.Physical.Preparation
