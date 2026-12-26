module
public import WindowTexActualR6EpochSentinelCue79ReturnRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texActualCue79ReturnProducingRetagRun {n Q a b : Nat}
    (L : Table n a b) (S : Table Q a b) (mode output : Fin n→Fin Q)
    (c : Configuration n a b) (cut : Nat)
    (cfg : Configuration n a b→Configuration Q a b)
    (fields : ∀ d,cfg d=⟨output d.state,d.tapeA,d.tapeB,d.headA,d.headB⟩)
    (rows : ∀ i x y,let row:=L i x y
      S (mode i) x y=⟨output row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (before : ∀ t<cut,output (run L c t).state=mode (run L c t).state) :
    ∀ t≤cut,run S (cfg c) t=cfg (run L c t) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have ht' : t<cut := ht
    have prior:=ih (Nat.le_of_lt ht')
    change step S (run S (cfg c) t)=cfg (step L (run L c t))
    rw [prior]
    let d:=run L c t
    change step S (cfg d)=cfg (step L d)
    rw [fields d,fields (step L d)]
    have ordinary : output d.state=mode d.state := before t ht'
    have row:=rows d.state (d.tapeA d.headA) (d.tapeB d.headB)
    unfold step
    dsimp only
    rw [ordinary,row]

/-- Exact measured physical local first-return copyback mounted on the
same selected R6/epoch/sentinel fixed table. Both heads and complete
tapes agree for every paid prefix. No extra retag tick. -/
theorem texActualR6EpochSentinelCue79ReturnPaidMaterial {q a p b r opening closing : Nat}
    (W : TexActualR6CoreWidthsMaterial) (hLane : 0<W.lanes) (gr : 0<r)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Table q (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (full : Table W.startupModes (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (H : Table 3 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (put : Fin (2*a)→Bool→Bool→Fin (2*a))
    (loB hiB : Fin (r*TexActualR6DecoderRawBMaterial p b)→Bool)
    (lowA : Fin (2*a)→Bool) (localBank : Table 79 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (zeroStop positiveStop : Fin 79) (next : Fin (q+texActualR6CoreExtraMaterial W))
    (nextApart : ∀ i,texActualR6Cue79ReturnModeMaterial q W hLane i≠next)
    (rest suffix : Fin (texActualR6CoreExtraMaterial W)→Fin (2*a)→Fin (r*TexActualR6DecoderRawBMaterial p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (movingEntry : Fin W.movingCopy)
    (token : Fin (r*TexActualR6DecoderRawBMaterial p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) (r*TexActualR6DecoderRawBMaterial p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home low : Fin a→Bool)
    (c : Configuration 79 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (cut : Nat) (positive : 0<cut)
    (first : ∀ t<cut,(run localBank c t).state≠zeroStop ∧ (run localBank c t).state≠positiveStop)
    (hit : (run localBank c cut).state=zeroStop ∨ (run localBank c cut).state=positiveStop) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let returnDirect:=texActualR6Cue79ReturnDirectMaterial W hLane localBank zeroStop positiveStop next rest
    let direct:=texActualR6FirstResetDirectMaterial W put loB hiB lowA (texActualR6Cue79ReturnEmbedIndexMaterial W hLane 0) returnDirect
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry
      direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let mode:=fun i=>lift (texActualR6Cue79ReturnModeMaterial q W hLane i)
    let output:=fun i=>lift (texActualR6Cue79ReturnOutputMaterial q W hLane zeroStop positiveStop next i)
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    let L:=localBank
    let R:=run L c
    let seed : Configuration ((q+texActualR6CoreExtraMaterial W)+E+1) (2*a) (r*TexActualR6DecoderRawBMaterial p b):=
      ⟨mode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let cfg:=fun d : Configuration 79 (2*a) (r*TexActualR6DecoderRawBMaterial p b)=>
      (⟨output d.state,d.tapeA,d.tapeB,d.headA,d.headB⟩ :
        Configuration ((q+texActualR6CoreExtraMaterial W)+E+1) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    let P:=run S seed
    (∀ t≤cut,P t=cfg (R t)) ∧
    (∀ t<cut,(P t).state≠lift zero) ∧
    (∀ t<cut,(P t).state≠lift next) ∧
    (P cut).state=lift next := by
  intro E repaintStart returnDirect direct core lift mode output peek zero prod live done code S L R seed cfg P
  obtain ⟨awayZero,awayNext,final,ordinary,rows⟩:=texActualR6EpochSentinelCue79ReturnRowsMaterial W hLane gr hd hr old full
    allocatorStop oldA H B ingressEntry put loB hiB lowA localBank zeroStop positiveStop next nextApart rest suffix movingEntry token T rootEntry home low
  have before : ∀ t<cut,output (R t).state=mode (R t).state :=
    fun t ht=>ordinary _ (first t ht).1 (first t ht).2
  have seedEq : seed=cfg c := by
    have h : output c.state=mode c.state :=before 0 positive
    change (⟨mode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩ :
      Configuration ((q+texActualR6CoreExtraMaterial W)+E+1) (2*a) (r*TexActualR6DecoderRawBMaterial p b))=
      ⟨output c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩
    rw [h]
  have same : ∀ t≤cut,P t=cfg (R t) := by
    intro t ht
    change run S seed t=cfg (R t)
    rw [seedEq]
    exact texActualCue79ReturnProducingRetagRun L S mode output c cut cfg (fun _=>rfl) rows before t ht
  refine ⟨same,?_,?_,?_⟩
  · intro t ht
    have hs:=congrArg Configuration.state (same t (Nat.le_of_lt ht))
    change (P t).state=output (R t).state at hs
    rw [hs,before t ht]
    exact awayZero (R t).state
  · intro t ht
    have hs:=congrArg Configuration.state (same t (Nat.le_of_lt ht))
    change (P t).state=output (R t).state at hs
    rw [hs,before t ht]
    exact awayNext (R t).state
  · have hs:=congrArg Configuration.state (same cut (Nat.le_refl cut))
    change (P cut).state=output (R cut).state at hs
    exact hs.trans (final _ hit)

end TwoTapes.Physical.Preparation
