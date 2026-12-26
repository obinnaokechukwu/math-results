module
public import WindowTexActualEpochSentinelBankPaidMaterial
public import WindowTexActualEpochNamedBankRoutesMaterial
public import WindowTexActualEpochRootCallerAuthorReadbackMaterial
public import WindowTexActualRootFreshGuidePaintBackCompositionMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Fix both actual root opening and actual caller author tables
in the one epoch table before any execution. Other phase tables
remain explicit factory inputs until their genuine constructions. -/
def texActualEpochUnitOpenAuthorPhasesMaterial {a b r opening closing : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r)
    (rest : TexActualEpochGlobalPhaseTablesMaterial a (r*UnitRulerB (TexChildHeaderAlphabet b)) opening closing)
    (unitOpen : Table 12 a (r*UnitRulerB (TexChildHeaderAlphabet b))) :
    TexActualEpochGlobalPhaseTablesMaterial a (r*UnitRulerB (TexChildHeaderAlphabet b)) opening closing :=
  {rest with unitOpen:=unitOpen,author:=texActualEpochRootCallerAuthorTableMaterial hb hr gr}

/-- Actual same-program composition: 11 local opening ticks plus
the existing terminal dispatch to the real author, then 2 actual
caller-author ticks plus the real author terminal dispatch to the
launch selector. The true local opener receipt is explicit, and
the next physical seed is its actual attained tapes/heads, not a
separately chosen configuration. The launch is not yet executed. -/
theorem texActualEpochUnitOpenAuthorMountedMaterial {q a b r opening closing : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r)
    (core : Table q (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b)))
    (rest : TexActualEpochGlobalPhaseTablesMaterial (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b)) opening closing)
    (unitOpen : Table 12 (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b)))
    (peek rootEntry zero producerOld liveOld doneOld : Fin q) (home low : Fin a → Bool)
    (c : Configuration 12 (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b)))
    (ownsA ownsB writesB : Int → Prop)
    (openCut : TexEpochMeasuredBankCut unitOpen c 11 (11:Fin 12) ownsA ownsB)
    (left : ownsB ((run unitOpen c 11).headB-1)) (grant : writesB ((run unitOpen c 11).headB-1)) :
    let T:=texActualEpochUnitOpenAuthorPhasesMaterial hb hr gr rest unitOpen
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let H:=texChildHeaderPackedWriter hb
    let token:=fun w=>H.token (unitRulerOld hr (stationarySlotOld gr w))
    let S:=texActualEpochSentinelTableMaterial core (texActualLaneGuideCallerCode gr) token T peek rootEntry zero
      (phaseSpliceOldMode E producerOld) (phaseSpliceOldMode E liveOld) (phaseSpliceOldMode E doneOld) home low
    let DO:=texActualEpochNamedBankMaterial q T 0
    let DA:=texActualEpochNamedBankMaterial q T 7
    let cfgOpen:=fun d : Configuration 12 (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b))=>
      (⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DO d.state),d.tapeA,d.tapeB,d.headA,d.headB⟩ :
        Configuration (q+E+1) (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b)))
    let cfgAuthor:=fun d : Configuration 3 (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b))=>
      (⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DA d.state),d.tapeA,d.tapeB,d.headA,d.headB⟩ :
        Configuration (q+E+1) (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b)))
    let seed:=cfgOpen c
    let openOut:=run unitOpen c 11
    let authorSeed : Configuration 3 (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b)):=
      ⟨0,openOut.tapeA,openOut.tapeB,openOut.headA,openOut.headB⟩
    let author:=texActualEpochRootCallerAuthorTableMaterial (a:=2*a) hb hr gr
    let authorOut:=run author authorSeed 2
    let R:=run S seed
    let z:=openOut.headB-1
    (∀ t≤11,R t=cfgOpen (run unitOpen c t)) ∧ R 12=cfgAuthor authorSeed ∧
    (∀ t≤2,R (12+t)=cfgAuthor (run author authorSeed t)) ∧
    R 15=⟨Fin.castSucc (texActualEpochGlobalLaunchModeMaterial q opening closing),authorOut.tapeA,authorOut.tapeB,authorOut.headA,authorOut.headB⟩ ∧
    (∀ t≤15,(R t).state≠texActualEpochSentinelOldModeMaterial opening closing zero) ∧
    (∀ t≤15,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (R 15).headA=openOut.headA ∧ (R 15).headB=openOut.headB ∧ (R 15).tapeA=openOut.tapeA ∧
    (∀ w,w≠z → (R 15).tapeB w=openOut.tapeB w) ∧
    texActualLaneGuideCallerCode gr ((R 15).tapeB z)=0 ∧
    token ((R 15).tapeB z)=false ∧
    H.first (unitRulerOld hr (stationarySlotOld gr ((R 15).tapeB z)))=false ∧
    H.last (unitRulerOld hr (stationarySlotOld gr ((R 15).tapeB z)))=false :=by
  intro T E H token S DO DA cfgOpen cfgAuthor seed openOut authorSeed author authorOut R z
  have localOpen : TexEpochMeasuredBankCut DO.table c 11 DO.terminal ownsA ownsB :=openCut
  have mountedOpen:=texActualEpochSentinelBankPaidMaterial core (texActualLaneGuideCallerCode gr) token T peek rootEntry zero
    producerOld liveOld doneOld home low DO (texActualEpochNamedBankMemberMaterial q T 0) c 11 ownsA ownsB localOpen
  obtain ⟨openAll,openAway,_openHit,openDispatch,openOwned⟩:=mountedOpen
  have openRows : ∀ t≤11,R t=cfgOpen (run unitOpen c t) :=openAll
  have openNext : DO.next=texActualEpochStaticBankModeMaterial DA (0:Fin 3) :=
    (texActualEpochNamedBankRoutesMaterial q T).2.2.2.2.2.2.2.2.1
  have follows : R 12=cfgAuthor authorSeed :=by
    have actual : R 12=⟨Fin.castSucc DO.next,openOut.tapeA,openOut.tapeB,openOut.headA,openOut.headB⟩ :=openDispatch
    rw [actual,openNext]
  have actualOpenOwnA : ownsA authorSeed.headA :=(openCut.visited 11 le_rfl).1
  have actualOpenOwnB : ownsB authorSeed.headB :=(openCut.visited 11 le_rfl).2
  obtain ⟨authorCut,authorHomeA,authorHomeB,authorA,_authorCode,_authorToken,otherB,_rawBody,_outerPayload,_lease⟩:=
    texActualEpochRootCallerAuthorMeasuredMaterial hb hr gr authorSeed rfl ownsA ownsB writesB actualOpenOwnA actualOpenOwnB left grant
  have localAuthor : TexEpochMeasuredBankCut DA.table authorSeed 2 DA.terminal ownsA ownsB :=authorCut
  have mountedAuthor:=texActualEpochSentinelBankPaidMaterial core (texActualLaneGuideCallerCode gr) token T peek rootEntry zero
    producerOld liveOld doneOld home low DA (texActualEpochNamedBankMemberMaterial q T 7) authorSeed 2 ownsA ownsB localAuthor
  obtain ⟨authorAll,authorAway,_authorHit,authorDispatch,authorOwned⟩:=mountedAuthor
  have shift (t : Nat) : R (12+t)=run S (cfgAuthor authorSeed) t :=by
    change run S seed (12+t)=_
    rw [texActualRootFreshGuideRunAddMaterial S seed 12 t]
    exact congrArg (fun state=>run S state t) follows
  have authorRows (t : Nat) (ht : t≤2) : R (12+t)=cfgAuthor (run author authorSeed t) :=by
    rw [shift]
    exact authorAll t ht
  have authorNext : DA.next=texActualEpochGlobalLaunchModeMaterial q opening closing :=
    (texActualEpochNamedBankRoutesMaterial q T).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have final : R 15=⟨Fin.castSucc (texActualEpochGlobalLaunchModeMaterial q opening closing),authorOut.tapeA,authorOut.tapeB,authorOut.headA,authorOut.headB⟩ :=by
    have actual : run S (cfgAuthor authorSeed) 3=⟨Fin.castSucc DA.next,authorOut.tapeA,authorOut.tapeB,authorOut.headA,authorOut.headB⟩ :=authorDispatch
    change R (12+3)=_
    rw [shift,actual,authorNext]
  have launchApart : Fin.castSucc (texActualEpochGlobalLaunchModeMaterial q opening closing)≠texActualEpochSentinelOldModeMaterial opening closing zero :=by
    intro eq
    have value:=congrArg Fin.val eq
    change q+(24+opening+closing+12+4+2+3+1)=zero.val at value
    have bound:=zero.isLt
    omega
  have readback:=texActualEpochRootCallerAuthorReadbackMaterial hb hr gr authorSeed rfl
  refine ⟨openRows,follows,authorRows,final,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    by_cases before:t≤11
    · exact openAway t before
    · by_cases atEnd:t=15
      · rw [atEnd,final]
        exact launchApart
      · let d:=t-12
        have bound : d≤2 :=by dsimp [d]; omega
        have date : t=12+d :=by dsimp [d]; omega
        rw [date,shift]
        exact authorAway d bound
  · intro t ht
    by_cases before:t≤12
    · exact openOwned t before
    · let d:=t-12
      have bound : d≤3 :=by dsimp [d]; omega
      have date : t=12+d :=by dsimp [d]; omega
      rw [date,shift]
      exact authorOwned d bound
  · rw [final]; exact authorHomeA
  · rw [final]; exact authorHomeB
  · rw [final]; exact authorA
  · intro w away
    rw [final]
    exact otherB w away
  · rw [final]; exact readback.2.1
  · rw [final]; exact readback.2.2.1
  · rw [final]; exact readback.2.2.2.1
  · rw [final]; exact readback.2.2.2.2

end TwoTapes.Physical.Preparation
