module
public import WindowTexOriginalHierarchySelectedMeasuredOnlineRepresentativeRateMaterial
public import WindowTexActualSelectedCompleteFixedColdBoundaryChoiceMaterial
public import WindowTexOriginalHierarchyOrdinaryPaddedNumericLanguageMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Select the actual common physical alphabet for the padded
ordinary decider. Its blank is the source machine's exact numeric
blank, not an implicit assumption that the original numeral is 0.
The chosen alphabet and the complete selected P are fixed before
all binary inputs, simulated times, or source schedules. -/
noncomputable def texHierarchySelectedOrdinaryReferenceAlphabetMaterial (D : TexHierarchyOrdinaryDeciderMaterial) :
    TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial (D.p+1) D.symbolCode.width:=
  let base:=texActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial (D.p+1) D.symbolCode.width
    (Nat.zero_lt_succ D.p) (Nat.zero_lt_of_lt (D.symbolCode.equiv D.blank).isLt)
  {base with blank:=D.symbolCode.equiv D.blank}

/-- The actual arbitrary ordinary multitape decider, after native
input-lane permutation/finite alphabet recoding and one parked
tape, is compiled into an actual fixed ordinary two-tape
description. The statement is local to a genuinely attained
measured prefix of the once-selected complete R6 program; it
does not claim that such prefixes exist before the physical root
I4 construction is proved. -/
theorem texHierarchySelectedOrdinaryReferenceAtMeasuredPrefixMaterial (D : TexHierarchyOrdinaryDeciderMaterial)
    (K startupConstant : Nat):
    let k:=D.p+1
    let g:=D.symbolCode.width
    let X:=texHierarchySelectedOrdinaryReferenceAlphabetMaterial D
    let hk : 0<k:=Nat.zero_lt_succ D.p
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let q:=0+texActualR6CoreExtraMaterial W
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let B:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p (UnitRulerB X.base)
    let T:=texActualSelectedCompleteFixedEpochBanksChoiceMaterial X
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let extra:=texActualEpochGlobalExtraMaterial pos.count close.count
    let P:=texActualSelectedCompleteFixedProgramChoiceMaterial X hk K
    let DO:=texActualEpochNamedBankMaterial q T 0
    let mode:=Fin.castSucc (texActualEpochStaticBankModeMaterial DO (0:Fin 12))
    let inputA:=texActualEpochRootProductOrdinaryInputWordMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.C.EP X.C.EG X.coldA X.blank
    let V:=texHierarchyOrdinaryPaddedNumericTableMaterial D
    let answer:=fun r:Fin D.stateCode.width=>D.answer (D.stateCode.equiv.symm r)
    let physical:=texActualFixedSplitControlFinEquivMaterial (q+extra+1) (10*B^5+1) 1 k g
    let M:=texHierarchyInternalizedTaggedBinaryRepresentativeMaterial physical P V answer inputA X.coldB X.blank
      (D.symbolCode.equiv D.zero) (D.symbolCode.equiv D.one) (.inl (mode,(0:Fin 1))) (D.stateCode.equiv D.entry)
    let price:=texOriginalActualFixedGlobalPrice k K (k+10) startupConstant
    let arena:=texActualOuterEpochArenaRadiusMaterial k K
    ∃ C : ℝ,0≤C ∧
    ∀ (bits : List Bool) (n paid : Nat) (_positive : 0<n) (verdict : Bool)
      (_first : TexHierarchyOrdinaryFirstHaltMaterial D bits n verdict) (coins : CoinTable)
      (finish : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl (q+extra+1) (10*B^5+1) 1 k g))
        (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction k (Fin g)))
      (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
      (current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree),
      let ordinary:=texHierarchyOrdinaryBinaryInputAtMaterial X.blank (D.symbolCode.equiv D.zero) (D.symbolCode.equiv D.one) bits
      let c : Configuration (q+extra+1) A B:=⟨mode,fun z=>inputA (ordinary z),fun _=>X.coldB,0,0⟩
      let start:=texActualNonrootPhysicalWrap (u:=10*B^5+1) c (0:Fin 1) 0 0 0
        (none : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      let initial:=texHierarchyOrdinaryPaddedNumericColdMaterial D bits
      let logical : TexActualVirtualRecordMaterial k g:=⟨fun j z=>if j.val=0 then ordinary z else X.blank,fun _=>0⟩
      let commands:=texHierarchyOrdinaryFiniteCommandsMaterial V initial n
      let extended:=texActualFiniteCommandExtensionMaterial commands (texActualFiniteParallelPaddingMaterial X.blank)
      TexActualOuterMeasuredPrefixMaterial P extended coins price arena (1+(n+1).log2) paid (fun _=>0)
        start finish rows logical current reports trees →
      ∃ t,
        (∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
          (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none) ∧
        M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
          (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some verdict ∧
        (t:ℝ)≤C*originalPaperRealRoundRate (n:ℝ):=by
  intro k g X hk W q a A B T pos close extra P DO mode inputA V answer physical M price arena
  have noCoin : ∀ st xs,P.asks st xs=false:=by
    unfold P texActualSelectedCompleteFixedProgramChoiceMaterial
    dsimp only
    apply texActualSelectedFixedSplitProgramNeverAsksCoinMaterial
  obtain ⟨C,nonneg,rate⟩:=texHierarchySelectedMeasuredOnlineRepresentativeRateMaterial physical P V answer inputA X.coldB X.blank
    (D.symbolCode.equiv D.zero) (D.symbolCode.equiv D.one) mode (0:Fin 1) (D.stateCode.equiv D.entry) price arena noCoin
  refine ⟨C,nonneg,?_⟩
  intro bits n paid positive verdict first coins finish rows current reports trees ordinary c start initial logical commands extended measured
  have numeric:=texHierarchyOrdinaryPaddedNumericFirstHaltMaterial D bits n verdict first
  have initialLogical : texHierarchyOrdinaryVirtualRecordMaterial initial=logical:=
    texHierarchyPaddedNumericVirtualColdRecordMaterial D bits
  have full : TexActualOuterMeasuredPrefixMaterial P extended coins price arena (1+(n+1).log2) paid (fun _=>0)
      start finish rows (texHierarchyOrdinaryVirtualRecordMaterial initial) current reports trees:=by
    rw [initialLogical]
    exact measured
  exact rate bits initial rfl n paid positive verdict coins finish rows current reports trees numeric.1 numeric.2 full

end TwoTapes.Physical.Preparation
