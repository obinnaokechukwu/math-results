module
public import WindowTexActualR6EpochSentinelFirstIngressRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texActualFirstIngressProducingRetagRun {n Q a b : Nat}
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

/-- Exact physical mounting of the actual local ingress paid prefix
into the same fixed global R6/epoch/sentinel program. Both local
terminal addresses are avoided before the measured cut. At the
producing cut the actual local terminal determines the existing
global prepared or zero dispatch. Every physical tape and both
heads agree at every paid prefix, including the producing tick;
no second terminal transition is inserted. -/
theorem texActualR6EpochSentinelFirstIngressPaidMaterial {q a p b r k opening closing : Nat}
    (W : TexActualR6CoreWidthsMaterial) (gr : 0<r)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Table q (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (full : Table W.startupModes (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (H : Table 3 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
    (C : TexActualR6FirstDirectFixedBanksMaterial k (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (direct rest : Fin (texActualR6CoreExtraMaterial W)→Fin (2*a)→Fin (r*TexActualR6DecoderRawBMaterial p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (token : Fin (r*TexActualR6DecoderRawBMaterial p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) (r*TexActualR6DecoderRawBMaterial p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home low : Fin a→Bool)
    (c : Configuration (texActualR6FirstDirectIngressModeCountMaterial k) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (cut : Nat) (positive : 0<cut)
    (first : ∀ t<cut,
      (run (texActualR6FirstDirectFixedIngressTableMaterial C) c t).state≠texActualR6FirstDirectPositiveTerminalMaterial k ∧
      (run (texActualR6FirstDirectFixedIngressTableMaterial C) c t).state≠texActualR6FirstDirectZeroTerminalMaterial k) :
    let entry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B entry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let mode:=fun i=>lift (texActualR6FirstIngressLocalModeMaterial q W width i)
    let output:=fun i=>lift (texActualR6FirstIngressOutputModeMaterial q W width i)
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prepared:=texActualR6PreparedModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    let L:=texActualR6FirstDirectFixedIngressTableMaterial C
    let R:=run L c
    let seed : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
        (2*a) (r*TexActualR6DecoderRawBMaterial p b):=⟨mode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let cfg:=fun d : Configuration (texActualR6FirstDirectIngressModeCountMaterial k) (2*a) (r*TexActualR6DecoderRawBMaterial p b)=>
      (⟨output d.state,d.tapeA,d.tapeB,d.headA,d.headB⟩ :
        Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
          (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    let P:=run S seed
    (∀ t≤cut,P t=cfg (R t)) ∧
    (∀ t<cut,(P t).state≠lift zero) ∧
    ((R cut).state=texActualR6FirstDirectPositiveTerminalMaterial k→(P cut).state=lift prepared) ∧
    ((R cut).state=texActualR6FirstDirectZeroTerminalMaterial k→(P cut).state=lift zero) := by
  intro entry suffix core lift mode output peek zero prepared prod live done code S L R seed cfg P
  obtain ⟨away,_,pos,unit,ordinary,rows⟩:=texActualR6EpochSentinelFirstIngressRowsMaterial W gr hd hr old full
    allocatorStop oldA H B width C direct rest repaintStart movingEntry token T rootEntry home low
  have before : ∀ t<cut,output (R t).state=mode (R t).state := by
    intro t ht
    have h:=first t ht
    exact ordinary _ h.1 h.2
  have seedEq : seed=cfg c := by
    have h : output c.state=mode c.state :=before 0 positive
    change (⟨mode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩ :
      Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
        (2*a) (r*TexActualR6DecoderRawBMaterial p b))=
      ⟨output c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩
    rw [h]
  have same : ∀ t≤cut,P t=cfg (R t) := by
    intro t ht
    change run S seed t=cfg (R t)
    rw [seedEq]
    exact texActualFirstIngressProducingRetagRun L S mode output c cut cfg (fun _=>rfl) rows before t ht
  refine ⟨same,?_,?_,?_⟩
  · intro t ht
    -- State equality is projected from the literal whole configuration.
    have hs:=congrArg Configuration.state (same t (Nat.le_of_lt ht))
    change (P t).state=output (R t).state at hs
    rw [hs,before t ht]
    exact away (R t).state
  · intro finish
    have hs:=congrArg Configuration.state (same cut (Nat.le_refl cut))
    change (P cut).state=output (R cut).state at hs
    exact hs.trans ((congrArg output finish).trans pos)
  · intro finish
    have hs:=congrArg Configuration.state (same cut (Nat.le_refl cut))
    change (P cut).state=output (R cut).state at hs
    exact hs.trans ((congrArg output finish).trans unit)

end TwoTapes.Physical.Preparation
