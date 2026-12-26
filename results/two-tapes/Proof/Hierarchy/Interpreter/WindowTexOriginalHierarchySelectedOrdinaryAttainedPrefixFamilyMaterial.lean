module
public import WindowTexOriginalHierarchySelectedOrdinaryReferenceAtMeasuredPrefixMaterial
public import WindowTexOriginalHierarchyRealRateBoundedArgumentMaterial
public import WindowTexOriginalHierarchyOrdinaryInitialHaltRepresentativeMaterial
import Mathlib.Tactic.Linarith

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Exact pending physical premise for the ordinary hierarchy:
for the once-chosen selected actual R6 simulator of D, supply
the actual attained dyadic prefix on the finite ordinary command
list. This is precisely the physical epoch theorem's conclusion,
not a newly assumed per-child result, virtual execution, or bound.
The ordinary input and blank are fixed by D's actual finite code. -/
def TexHierarchySelectedOrdinaryAttainedPrefixFamilyMaterial (D : TexHierarchyOrdinaryDeciderMaterial)
    (K startupConstant : Nat):Prop:=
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
  let price:=texOriginalActualFixedGlobalPrice k K (k+10) startupConstant
  let arena:=texActualOuterEpochArenaRadiusMaterial k K
  ∀ (bits : List Bool) (n : Nat),0<n →
    let ordinary:=texHierarchyOrdinaryBinaryInputAtMaterial X.blank (D.symbolCode.equiv D.zero) (D.symbolCode.equiv D.one) bits
    let c : Configuration (q+extra+1) A B:=⟨mode,fun z=>inputA (ordinary z),fun _=>X.coldB,0,0⟩
    let start:=texActualNonrootPhysicalWrap (u:=10*B^5+1) c (0:Fin 1) 0 0 0
      (none : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    let initial:=texHierarchyOrdinaryPaddedNumericColdMaterial D bits
    let logical : TexActualVirtualRecordMaterial k g:=⟨fun j z=>if j.val=0 then ordinary z else X.blank,fun _=>0⟩
    let commands:=texHierarchyOrdinaryFiniteCommandsMaterial V initial n
    let extended:=texActualFiniteCommandExtensionMaterial commands (texActualFiniteParallelPaddingMaterial X.blank)
    ∃ (paid : Nat)
      (finish : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl (q+extra+1) (10*B^5+1) 1 k g))
        (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction k (Fin g)))
      (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
      (current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree),
      TexActualOuterMeasuredPrefixMaterial P extended (fun _ _=>false) price arena (1+(n+1).log2) paid
        (fun _=>0) start finish rows logical current reports trees

/-- Exact fixed two-tape description corresponding to the chosen
ordinary source. It is the literal M of the verified measured
representative theorem, with its actual ordinary entry and the
same selected physical input/blank translation. -/
noncomputable def texHierarchySelectedOrdinaryRepresentativeChoiceMaterial (D : TexHierarchyOrdinaryDeciderMaterial) (K : Nat):
    Σ q : Nat,Σ a : Nat,TexHierarchyTwoTapeMachineMaterial q a:=
  let k:=D.p+1
  let g:=D.symbolCode.width
  let X:=texHierarchySelectedOrdinaryReferenceAlphabetMaterial D
  let hk : 0<k:=Nat.zero_lt_succ D.p
  let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
  let q:=0+texActualR6CoreExtraMaterial W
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
  ⟨_,_,M⟩

/-- Actual ordinary DT(f) witness gives the required eventual
two-tape representative with the original real F-rate, once the
exact selected physical prefix family is attained. The positive
case uses the genuine first virtual halt and actual finite trace;
the zero-round case uses its actual one-state ordinary machine.
No source running time, alphabet member, or fixed machine is
chosen from the input-dependent physical cutoff. -/
theorem texHierarchyOrdinaryTwoTapeRepresentativeFromAttainedPrefixesMaterial
    (D : TexHierarchyOrdinaryDeciderMaterial) (language : List Bool→Bool)
    (f : Nat→Nat) (bound N K startupConstant : Nat)
    (total : ∀ bits,∃ t,TexHierarchyOrdinaryFirstHaltMaterial D bits t (language bits))
    (timeBound : ∀ bits,N≤bits.length→∃ t≤bound*f bits.length,
      TexHierarchyOrdinaryFirstHaltMaterial D bits t (language bits))
    (prefixes : TexHierarchySelectedOrdinaryAttainedPrefixFamilyMaterial D K startupConstant):
    ∃ q a : Nat,∃ M : TexHierarchyTwoTapeMachineMaterial q a,∃ scale C : ℝ,∃ N0 : Nat,
      1≤scale ∧ 0≤C ∧
      ∀ bits : List Bool,N0≤bits.length→∃ t : Nat,
        (∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
          (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none) ∧
        M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
          (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some (language bits) ∧
        (t:ℝ)≤C*originalPaperRealRoundRate (scale*(f bits.length:ℝ)):=by
  cases entry : D.answer D.entry with
  | some b=>
    refine ⟨1,3,texHierarchyConstantTwoTapeMachineMaterial b,1,0,N,le_refl _,le_refl _,?_⟩
    intro bits _
    obtain ⟨t,zero,first,last⟩:=texHierarchyOrdinaryInitialHaltRepresentativeMaterial D language b entry total bits
    exact ⟨t,first,last,by rw [zero];simp⟩
  | none=>
    let chosen:=texHierarchySelectedOrdinaryRepresentativeChoiceMaterial D K
    obtain ⟨C,nonneg,actualRate⟩:=texHierarchySelectedOrdinaryReferenceAtMeasuredPrefixMaterial D K startupConstant
    let scale : ℝ:=(bound:ℝ)+1
    let A : ℝ:=1+1/(Real.log 2)^2
    have scaleOne : 1≤scale:=by dsimp [scale];linarith [show (0:ℝ)≤(bound:ℝ) from Nat.cast_nonneg _]
    have Apos : 0≤A:=by
      dsimp [A]
      exact add_nonneg (by norm_num) (div_nonneg (by norm_num) (sq_nonneg _))
    refine ⟨chosen.1,chosen.2.1,chosen.2.2,scale,C*A,N,scaleOne,mul_nonneg nonneg Apos,?_⟩
    intro bits long
    obtain ⟨n,nBound,first⟩:=timeBound bits long
    have positive : 0<n:=by
      by_cases zero : n=0
      · subst n
        have impossible:=first.2
        change D.answer D.entry=some (language bits) at impossible
        rw [entry] at impossible
        cases impossible
      · exact Nat.pos_of_ne_zero zero
    obtain ⟨paid,finish,rows,current,reports,trees,measured⟩:=prefixes bits n positive
    obtain ⟨t,firstPhysical,haltPhysical,rate⟩:=actualRate bits n paid positive (language bits) first
      (fun _ _=>false) finish rows current reports trees measured
    refine ⟨t,firstPhysical,haltPhysical,?_⟩
    have nOne : (1:ℝ)≤n:=by exact_mod_cast (show 1≤n from positive)
    have size : (n:ℝ)≤scale*(f bits.length:ℝ):=calc
      _≤(bound:ℝ)*(f bits.length:ℝ):=by exact_mod_cast nBound
      _≤scale*(f bits.length:ℝ):=mul_le_mul_of_nonneg_right (by dsimp [scale];linarith) (Nat.cast_nonneg _)
    have comparison : originalPaperRealRoundRate (n:ℝ)≤A*originalPaperRealRoundRate (scale*(f bits.length:ℝ)):=
      texHierarchyRealRateBoundedArgumentMaterial (n:ℝ) (scale*(f bits.length:ℝ)) nOne size
    calc
      _≤C*originalPaperRealRoundRate (n:ℝ):=rate
      _≤C*(A*originalPaperRealRoundRate (scale*(f bits.length:ℝ))):=mul_le_mul_of_nonneg_left comparison nonneg
      _=(C*A)*originalPaperRealRoundRate (scale*(f bits.length:ℝ)):=by rw [mul_assoc]

end TwoTapes.Physical.Preparation
