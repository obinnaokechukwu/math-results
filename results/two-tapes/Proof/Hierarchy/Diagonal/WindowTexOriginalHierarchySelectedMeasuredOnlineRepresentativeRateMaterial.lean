module
public import WindowTexOriginalHierarchySelectedMeasuredOnlineCutFirstHaltMaterial
public import WindowTexActualOuterMeasuredFiniteInputAllPositiveRealRateAllVisitMaterial
import Mathlib.Tactic.Linarith

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One literal compiled ordinary binary two-tape machine, fixed
before any word or source halt time, inherits the manuscript's
actual measured online F(T) bound. The sole physical input is an
attained dyadic prefix of that same selected online simulator from
its actual literal cold configuration. No existence of a recursive
epoch is supplied by this reduction lemma. -/
theorem texHierarchySelectedMeasuredOnlineRepresentativeRateMaterial {q u v a b k g m w : Nat}
    (physical : TexUnitSplitControl q u v k g≃Fin w)
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k (Fin m) (Fin g)) (answer : Fin m→Option Bool)
    (inputA : Fin g→Fin a) (coldB : Fin b) (blank zero one : Fin g)
    (mode : Fin q) (virt : Fin v) (startV : Fin m) (price arena : Nat)
    (noCoin : ∀ q xs,P.asks q xs=false):
    let M:=texHierarchyInternalizedTaggedBinaryRepresentativeMaterial physical P V answer inputA coldB blank zero one
      (.inl (mode,virt)) startV
    ∃ C : ℝ,0≤C ∧
    ∀ (bits : List Bool) (initial : TexHierarchyOrdinaryConfigurationMaterial k (Fin m) (Fin g))
      (_initialState : initial.state=startV)
      (T paid : Nat) (_positive : 0<T) (verdict : Bool) (coins : CoinTable)
      (finish : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
        (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
      (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
      (current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree),
      (∀ j<T,answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) j initial).state=none) →
      answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) T initial).state=some verdict →
      let c : Configuration q a b:=
        ⟨mode,fun z=>inputA (texHierarchyOrdinaryBinaryInputAtMaterial blank zero one bits z),fun _=>coldB,0,0⟩
      let start:=texActualNonrootPhysicalWrap (u:=u) c virt 0 0 0
        (none : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      let commands:=texHierarchyOrdinaryFiniteCommandsMaterial V initial T
      let extended:=texActualFiniteCommandExtensionMaterial commands (texActualFiniteParallelPaddingMaterial blank)
      TexActualOuterMeasuredPrefixMaterial P extended coins price arena (1+(T+1).log2) paid (fun _=>0)
        start finish rows (texHierarchyOrdinaryVirtualRecordMaterial initial) current reports trees →
      ∃ t,
        (∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
          (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none) ∧
        M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
          (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some verdict ∧
        (t:ℝ)≤C*originalPaperRealRoundRate (T:ℝ):=by
  intro M
  obtain ⟨E,A,hE,hA,allPositive⟩:=texActualOuterMeasuredFiniteInputAllPositiveRealRateAllVisitMaterial k g price arena
  refine ⟨E+12*A,by linarith,?_⟩
  intro bits initial initialState T paid positive verdict coins finish rows current reports trees haltBefore haltAt c start commands extended measured
  have len : commands.length=T:=texHierarchyOrdinaryFiniteCommandsLengthMaterial V initial T
  have full : TexActualOuterMeasuredPrefixMaterial P extended coins price arena (1+(commands.length+1).log2)
      paid (fun _=>0) start finish rows (texHierarchyOrdinaryVirtualRecordMaterial initial) current reports trees:=by
    rw [len]
    exact measured
  obtain ⟨mid,before,logicalMid,past,virtual,written,cut,_actual,cursor,_ordinal,pending,
    _intakes,_replies,_values,consults,rate,_space,_visits,_finalSpace⟩:=
    allPositive P commands blank coins paid (fun _=>0) start finish rows
      (texHierarchyOrdinaryVirtualRecordMaterial initial) current reports trees
      (by rw [len];exact positive) rfl full
  obtain ⟨endControl,endMode⟩:=pending
  rw [len] at virtual cut cursor consults rate
  obtain ⟨t,bound,first,last⟩:=texHierarchySelectedMeasuredOnlineCutFirstHaltMaterial physical P V answer initial startV
    initialState inputA coldB blank zero one mode virt bits coins T paid verdict mid before logicalMid past
    noCoin haltBefore haltAt cursor endControl endMode cut virtual written consults
  refine ⟨t,first,last,?_⟩
  exact (Nat.cast_le.mpr bound).trans rate

end TwoTapes.Physical.Preparation
