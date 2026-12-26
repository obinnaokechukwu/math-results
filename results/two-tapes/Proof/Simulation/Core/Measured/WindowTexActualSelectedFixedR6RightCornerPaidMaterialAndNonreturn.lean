module
public import WindowTexActualFirstStartupSentinelModesNeverReturnedMaterial
public import WindowTexActualR6EpochSentinelRightCornerRowsMaterial
public import WindowTexActualSelectedFixedR6StrictChildCallerMaterial
public import WindowTexRefinedActualPostAllocatorRightCorner
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual selected home-done caller moves to the genuine
right corner Bc-1 on the very same fixed physical P. The actual
selected B second-short high determines H, the actual parity
anchor gives width+1 paid ticks; homeDone produces H0 itself.
All future reached H configurations are derived from the
native measured corner and the exact actual core/epoch/sentinel
mount. Every paid old-mode prefix gives actual quiet Work, the
already authored outer A marker and entire A/B words are held.
No hypothetical global corner or mounted-row assumption. -/
theorem texActualSelectedFixedR6RightCornerPaidMaterialAndNonreturn
    {q a rA p b h k g opening closing : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hrA : 0<rA)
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
    (B : Table (2+(4*(W.blocks+2)+16)+3) (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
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
    (ordinal coin cursor m K : Nat) (mp : 0<m)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (B0 Bc : Int)
    (c : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
      (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (ownsA ownsB : Int→Prop)
    (park : ownsA c.headA)
    (atB : c.headB=texSlotKNavAnchor B0 m K)
    (align : B0+Int.ofNat (m-1)=Bc-2)
    (grant : ∀ z,B0≤z→z≤Bc-1→ ownsB z) :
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
    let cmode:=fun i : Fin 3=>lift (texActualR6CoreModeMaterial q W 0 (texActualR6StartupRightCornerLocalModeMaterial W i))
    let cfg:=fun x : Configuration 3 A D=>(⟨cmode x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration Q A D)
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
    let seed : Configuration 3 A D:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let HR:=run H seed
    let R:=run S c
    let paid:=(if K%2=0 then 1 else m)+1
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    c.state=Fin.castSucc done →
    (∀ i<m,highB (c.tapeB (B0+Int.ofNat i))=decide (i+1=m)) →
    0<paid ∧ paid≤m+1 ∧
    (∀ t≤paid,0<t→R t=cfg (HR t)) ∧
    (R paid).state=cmode 2 ∧ (R paid).headA=c.headA ∧ (R paid).headB=Bc-1 ∧
    (∀ t≤paid,(R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤paid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) ∧
    (∀ t≤paid,(R t).state≠returned) := by
  intro E A D Q home low high oldA gr highB H raw base U V read token put unit launch core lift cmode cfg zero returned
    code prod live done S P seed HR R paid wrap atDone chart
  have native:=texRefinedActualPostAllocatorRightCorner highB seed rfl m K mp B0 Bc atB align chart ownsA ownsB park grant
  have rows:=texActualR6EpochSentinelRightCornerRowsMaterial W gr hd hr old full allocatorStop oldA H B
    ingressEntry direct suffix repaintStart movingEntry token T rootEntry home low
  have first : R 1=cfg (HR 1) := by
    change step S c=cfg (step H seed)
    have row : S c.state (c.tapeA c.headA) (c.tapeB c.headB)=
        ⟨cmode (H 0 (c.tapeA c.headA) (c.tapeB c.headB)).state,
          (H 0 (c.tapeA c.headA) (c.tapeB c.headB)).writeA,(H 0 (c.tapeA c.headA) (c.tapeB c.headB)).writeB,
          (H 0 (c.tapeA c.headA) (c.tapeB c.headB)).moveA,(H 0 (c.tapeA c.headA) (c.tapeB c.headB)).moveB⟩ := by
      rw [atDone]
      exact rows.2.2.1 _ _
    unfold step
    rw [row]
  have measured : ∀ t≤paid,0<t→R t=cfg (HR t) := by
    intro t
    induction t with
    | zero=>intro _ impossible; exact False.elim (Nat.lt_irrefl 0 impossible)
    | succ t ih =>
      intro ht _
      by_cases zeroTime:t=0
      · subst t
        exact first
      · have prev:=ih (by omega) (Nat.pos_of_ne_zero zeroTime)
        change step S (R t)=cfg (step H (HR t))
        rw [prev]
        let x:=HR t
        have liveMode : x.state≠2 := native.2.1 t (by omega)
        have row : S (cmode x.state) (x.tapeA x.headA) (x.tapeB x.headB)=
            ⟨cmode (H x.state (x.tapeA x.headA) (x.tapeB x.headB)).state,
              (H x.state (x.tapeA x.headA) (x.tapeB x.headB)).writeA,
              (H x.state (x.tapeA x.headA) (x.tapeB x.headB)).writeB,
              (H x.state (x.tapeA x.headA) (x.tapeB x.headB)).moveA,
              (H x.state (x.tapeA x.headA) (x.tapeB x.headB)).moveB⟩ :=
          rows.2.2.2 x.state liveMode (x.tapeA x.headA) (x.tapeB x.headB)
        change step S (cfg x)=cfg (step H x)
        unfold step
        change (⟨(S (cmode x.state) (x.tapeA x.headA) (x.tapeB x.headB)).state,
          overwrite x.tapeA x.headA (S (cmode x.state) (x.tapeA x.headA) (x.tapeB x.headB)).writeA,
          overwrite x.tapeB x.headB (S (cmode x.state) (x.tapeA x.headA) (x.tapeB x.headB)).writeB,
          x.headA+(S (cmode x.state) (x.tapeA x.headA) (x.tapeB x.headB)).moveA.delta,
          x.headB+(S (cmode x.state) (x.tapeA x.headA) (x.tapeB x.headB)).moveB.delta⟩ : Configuration Q A D)=_
        rw [row]
  have safe : ∀ t≤paid,(R t).state≠zero := by
    intro t ht
    by_cases z:t=0
    · subst t
      change c.state≠zero
      rw [atDone]
      exact rows.1
    · rw [measured t ht (Nat.pos_of_ne_zero z)]
      exact rows.2.1 (HR t).state
  have pos : 0<paid := by dsimp [paid]; omega
  have work:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch high unit (0:Fin 1) c source coins
    ordinal coin cursor paid latch (fun t ht=>safe t (Nat.le_of_lt ht))
  have echo {n : Nat} (w : Int→Fin n) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases same:i=z <;> simp [overwrite,same]
  have echoLocal : ∀ t,(HR t).tapeA=c.tapeA ∧ (HR t).tapeB=c.tapeB := by
    intro t
    induction t with
    | zero=>exact ⟨rfl,rfl⟩
    | succ t ih =>
      let x:=HR t
      have aWrite : (H x.state (x.tapeA x.headA) (x.tapeB x.headB)).writeA=x.tapeA x.headA := by
        unfold H texRefinedActualPostAllocatorRightCornerTable
        split
        · rfl
        · split <;> rfl
      have bWrite : (H x.state (x.tapeA x.headA) (x.tapeB x.headB)).writeB=x.tapeB x.headB := by
        unfold H texRefinedActualPostAllocatorRightCornerTable
        split
        · rfl
        · split <;> rfl
      change (step H x).tapeA=c.tapeA ∧ (step H x).tapeB=c.tapeB
      unfold step
      dsimp only
      rw [aWrite,bWrite,echo,echo]
      exact ih
  have allPrefix : ∀ t≤paid,(R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB := by
    intro t ht
    by_cases z:t=0
    · subst t
      exact ⟨rfl,rfl,(native.2.2.2.2.2.2.2 0 (Nat.zero_le _)).1,(native.2.2.2.2.2.2.2 0 (Nat.zero_le _)).2⟩
    · rw [measured t ht (Nat.pos_of_ne_zero z)]
      exact ⟨(echoLocal t).1,(echoLocal t).2,(native.2.2.2.2.2.2.2 t ht).1,(native.2.2.2.2.2.2.2 t ht).2⟩
  have nonreturn : ∀t≤paid,(R t).state≠returned:=by
    intro t ht
    by_cases h:t=0
    · subst t
      change c.state≠returned
      rw [atDone]
      exact (texActualFirstStartupSentinelModesNeverReturnedMaterial q opening closing W allocatorStop).2.1
        (texActualR6StartupSentinelHomeLocalMaterial W 1)
    · rw [measured t ht (Nat.pos_of_ne_zero h)]
      exact (texActualFirstStartupSentinelModesNeverReturnedMaterial q opening closing W allocatorStop).2.1
        (texActualR6StartupRightCornerLocalModeMaterial W (HR t).state)
  refine ⟨pos,native.1,measured,?_,?_,?_,allPrefix,work,nonreturn⟩
  · rw [measured paid (Nat.le_refl _) pos]
    change cmode (HR paid).state=cmode 2
    have mode2 : (HR paid).state=2 := native.2.2.1
    rw [mode2]
  · rw [measured paid (Nat.le_refl _) pos]
    exact native.2.2.2.1
  · rw [measured paid (Nat.le_refl _) pos]
    exact native.2.2.2.2.1

end TwoTapes.Physical.Preparation
