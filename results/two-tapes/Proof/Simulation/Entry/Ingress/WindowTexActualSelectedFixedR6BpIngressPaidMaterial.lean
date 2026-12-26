module
public import WindowTexActualR6EpochSentinelBpRowsMaterial
public import WindowTexActualSelectedFixedR6StrictChildCallerMaterial
public import WindowTexRefinedActualReverseTwoSidedBpBank
public import WindowTexRefinedActualPostAllocatorRightCorner
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual reached selected H2 passes through the literal two-sided
Bp author of the same fixed R6/epoch/sentinel P. The true long/short
and header charts at the reached H2 are the measured caller input.
All actual Bp local ticks are mounted, and the original startup
terminal alone pays the stationary transition to the selected
ingress entry. Bp is the original unary header origin, not its
post-header stripe root. The authored guide, exterior tape custody
and fixed virtual clock are the real measured outputs. No global
mount or future Bp author is a supplied premise. -/
theorem texActualSelectedFixedR6BpIngressPaidMaterial
    {q a rA p b h k g opening closing : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hrA : 0<rA)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hB : 0<TexFixedArithRaw b) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg : 0<h)
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (enc : Fin p≃(Fin k→Fin g×Bool))
    (old : Table q (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (full : Table W.startupModes (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (allocatorStop : Fin W.startupModes)
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (direct suffix : Fin (texActualR6CoreExtraMaterial W)→Fin (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))→
      Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b))→
      Instruction (q+texActualR6CoreExtraMaterial W) (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
        (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (blank : Fin g) (blankWord : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (ordinal coin cursor L m s : Nat) (mp : 0<m) (fit : m≤L) (positive : 0<s) (sFit : s≤L)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (Bp Bc : Int)
    (c : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
      (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (ownsA ownsB writeGuide : Int→Prop)
    (layout : Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(W.blocks+2)*m))
    (atCorner : c.headB=Bc-1)
    (leaseA : ∀ i<L,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ z,Bp≤z→z≤Bc-1 → ownsB z ∧ writeGuide z) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    let D:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hrA
    let low:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hrA
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
    let highB:=fun w : Fin D=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) highB
    let longLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texPreparedChildRawA hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let longHi:=fun w : Fin A=>rulerHighBit (unitRulerBits (texPreparedChildRawA hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let shortLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let shortHi:=high
    let B:=texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hd hr W.blocks longLo longHi shortLo shortHi
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hrA hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let bw:=2+(4*(W.blocks+2)+16)+3
    let bmode:=fun i : Fin bw=>lift (texActualR6CoreModeMaterial q W 0 (texActualR6StartupBpLocalModeMaterial W i))
    let hmode:=lift (texActualR6CoreModeMaterial q W 0 (texActualR6StartupRightCornerLocalModeMaterial W 2))
    let terminal:=phaseSpliceNewMode (2+(4*(W.blocks+2)+16)) (2:Fin 3)
    let next:=lift (texActualR6CoreModeMaterial q W 14 ingressEntry)
    let cfg:=fun x : Configuration bw A D=>(⟨bmode x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration Q A D)
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h)
      (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home low
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let seed2 : Configuration 2 A D:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let seed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg (4*(W.blocks+2)+16) seed2)
    let BR:=run B seed
    let R:=run S c
    let paid:=1+((W.blocks+2)*(m+m)+4*(L+L))+(s+1)
    let out:=R (paid+1)
    let guideRead:=texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    c.state=hmode →
    (∀ i<L,let w:=c.tapeA (c.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L)) →
    (∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m)) →
    (∀ i<s,(texChildHeaderPackedWriter hd).first
      (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i))))=decide (i=0)) →
    0<paid ∧ paid≤(2*(W.blocks+2)+11)*L ∧
    (∀ t≤paid,0<t→R t=cfg (BR t)) ∧
    (R paid).state=bmode terminal ∧ out.state=next ∧
    out.headA=c.headA ∧ out.headB=Bp ∧ out.tapeA=c.tapeA ∧
    (∀ z,Bp≤z→z≤Bc-1→guideRead (out.tapeB z)=(if z=Bp ∨ z=Bc-1 then 1 else 0)) ∧
    (∀ z,stationarySlotPayload gr (out.tapeB z)=stationarySlotPayload gr (c.tapeB z)) ∧
    (∀ z,z<Bp ∨ Bc-1<z → out.tapeB z=c.tapeB z) ∧
    (∀ t≤paid+1,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤paid+1,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) := by
  intro E A D Q home low high oldA gr highB H longLo longHi shortLo shortHi B raw base U V read token put unit launch core lift
    bw bmode hmode terminal next cfg zero returned code prod live done S P seed2 seed BR R paid out guideRead wrap
    atMode long short header
  have native:=texRefinedActualReverseTwoSidedBpMeasured hg h0 hc hb hp hB hd hr W.blocks L m s mp fit positive sFit
    longLo longHi shortLo shortHi seed2 rfl Bp Bc layout atCorner long short header ownsA ownsB writeGuide leaseA leaseB
  obtain ⟨cost,mode,early,atA,atB,tapeA,tags,outer,exterior,visits⟩:=native
  have rows:=texActualR6EpochSentinelBpRowsMaterial W gr hd hr old full allocatorStop oldA H B
    ingressEntry direct suffix repaintStart movingEntry token T rootEntry home low
  obtain ⟨awayH,awayB,_awayNext,entryRow,bodyRow,terminalRow⟩:=rows
  have first : R 1=cfg (BR 1) := by
    change step S c=cfg (step B seed)
    have row : S c.state (c.tapeA c.headA) (c.tapeB c.headB)=
        ⟨bmode (B 0 (c.tapeA c.headA) (c.tapeB c.headB)).state,
          (B 0 (c.tapeA c.headA) (c.tapeB c.headB)).writeA,(B 0 (c.tapeA c.headA) (c.tapeB c.headB)).writeB,
          (B 0 (c.tapeA c.headA) (c.tapeB c.headB)).moveA,(B 0 (c.tapeA c.headA) (c.tapeB c.headB)).moveB⟩ := by
      rw [atMode]
      exact entryRow _ _
    unfold step
    change (⟨(S c.state (c.tapeA c.headA) (c.tapeB c.headB)).state,
      overwrite c.tapeA c.headA (S c.state (c.tapeA c.headA) (c.tapeB c.headB)).writeA,
      overwrite c.tapeB c.headB (S c.state (c.tapeA c.headA) (c.tapeB c.headB)).writeB,
      c.headA+(S c.state (c.tapeA c.headA) (c.tapeB c.headB)).moveA.delta,
      c.headB+(S c.state (c.tapeA c.headA) (c.tapeB c.headB)).moveB.delta⟩ : Configuration Q A D)=_
    rw [row]
    have seedMode :
        phaseSpliceOldMode 3 (phaseSpliceOldMode (4*(W.blocks+2)+16) (0:Fin 2))=(0:Fin bw) := by
      apply Fin.ext
      rfl
    have seedEq : seed=(⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩ : Configuration bw A D) := by
      change (⟨phaseSpliceOldMode 3 (phaseSpliceOldMode (4*(W.blocks+2)+16) (0:Fin 2)),
        c.tapeA,c.tapeB,c.headA,c.headB⟩ : Configuration bw A D)=_
      rw [seedMode]
    rw [seedEq]
  have measured : ∀ t≤paid,0<t→R t=cfg (BR t) := by
    intro t
    induction t with
    | zero=>intro _ impossible; exact False.elim (Nat.lt_irrefl 0 impossible)
    | succ t ih =>
      intro ht _
      by_cases z:t=0
      · subst t
        exact first
      · have prev:=ih (by omega) (Nat.pos_of_ne_zero z)
        change step S (R t)=cfg (step B (BR t))
        rw [prev]
        let x:=BR t
        have liveMode : x.state≠terminal := early t (Nat.lt_of_succ_le ht)
        have row : S (bmode x.state) (x.tapeA x.headA) (x.tapeB x.headB)=
            ⟨bmode (B x.state (x.tapeA x.headA) (x.tapeB x.headB)).state,
              (B x.state (x.tapeA x.headA) (x.tapeB x.headB)).writeA,
              (B x.state (x.tapeA x.headA) (x.tapeB x.headB)).writeB,
              (B x.state (x.tapeA x.headA) (x.tapeB x.headB)).moveA,
              (B x.state (x.tapeA x.headA) (x.tapeB x.headB)).moveB⟩ :=
          bodyRow x.state liveMode (x.tapeA x.headA) (x.tapeB x.headB)
        change step S (cfg x)=cfg (step B x)
        unfold step
        change (⟨(S (bmode x.state) (x.tapeA x.headA) (x.tapeB x.headB)).state,
          overwrite x.tapeA x.headA (S (bmode x.state) (x.tapeA x.headA) (x.tapeB x.headB)).writeA,
          overwrite x.tapeB x.headB (S (bmode x.state) (x.tapeA x.headA) (x.tapeB x.headB)).writeB,
          x.headA+(S (bmode x.state) (x.tapeA x.headA) (x.tapeB x.headB)).moveA.delta,
          x.headB+(S (bmode x.state) (x.tapeA x.headA) (x.tapeB x.headB)).moveB.delta⟩ : Configuration Q A D)=_
        rw [row]
  have pos : 0<paid := by dsimp [paid]; omega
  have ready : R paid=cfg (BR paid) := measured paid (Nat.le_refl _) pos
  have readyMode : (R paid).state=bmode terminal := by
    rw [ready]
    exact congrArg bmode mode
  have echo {n : Nat} (w : Int→Fin n) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases same:i=z <;> simp [overwrite,same]
  have routed : out=(⟨next,(R paid).tapeA,(R paid).tapeB,(R paid).headA,(R paid).headB⟩ : Configuration Q A D) := by
    change step S (R paid)=_
    let x:=R paid
    have row : S x.state (x.tapeA x.headA) (x.tapeB x.headB)=⟨next,x.tapeA x.headA,x.tapeB x.headB,.stay,.stay⟩ := by
      change S (R paid).state (x.tapeA x.headA) (x.tapeB x.headB)=_
      rw [readyMode]
      exact terminalRow _ _
    change step S x=_
    unfold step
    rw [row]
    change (⟨next,overwrite x.tapeA x.headA (x.tapeA x.headA),overwrite x.tapeB x.headB (x.tapeB x.headB),
      x.headA+0,x.headB+0⟩ : Configuration Q A D)=_
    rw [echo,echo,Int.add_zero,Int.add_zero]
  have safe : ∀ t<paid+1,(R t).state≠zero := by
    intro t ht
    by_cases z:t=0
    · subst t
      change c.state≠zero
      rw [atMode]
      exact awayH
    · have eq:=measured t (by omega) (Nat.pos_of_ne_zero z)
      rw [eq]
      exact awayB (BR t).state
  have allVisits : ∀ t≤paid+1,ownsA (R t).headA ∧ ownsB (R t).headB := by
    intro t ht
    by_cases small:t≤paid
    · by_cases z:t=0
      · subst t
        exact visits 0 (Nat.zero_le _)
      · rw [measured t small (Nat.pos_of_ne_zero z)]
        exact visits t small
    · have date:t=paid+1 := by omega
      rw [date]
      change ownsA out.headA ∧ ownsB out.headB
      rw [routed,ready]
      exact visits paid (Nat.le_refl _)
  have work:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch high unit (0:Fin 1) c source coins
    ordinal coin cursor (paid+1) latch safe
  refine ⟨pos,cost,measured,readyMode,?_,?_,?_,?_,?_,?_,?_,allVisits,work⟩
  · rw [routed]
  · rw [routed,ready]
    exact atA
  · rw [routed,ready]
    exact atB
  · rw [routed,ready]
    exact tapeA
  · intro z lo hi
    rw [routed,ready]
    exact tags z lo hi
  · intro z
    rw [routed,ready]
    exact outer z
  · intro z ext
    rw [routed,ready]
    exact exterior z ext

end TwoTapes.Physical.Preparation
