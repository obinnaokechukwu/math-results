module
public import WindowTexOriginalHierarchyPhysicalSameAlphabetClockTerminalMaterial
public import WindowTexOriginalHierarchyPhysicalClockMeasuredMaterial
public import WindowTexOriginalHierarchyPrimitiveClockMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Consecutive supplied clock marks shift by one when its actual
clock head moves right. No data-dependent amount or extra
interpreted-step countdown is kept in finite control. -/
theorem texHierarchySameAlphabetPhysicalClockChartShiftMaterial (marks : Int→Option Bool) (clockHead : Int) (fuel : Nat)
    (chart : ∀ i≤fuel+1,marks (clockHead+Int.ofNat i)=some (decide (i<fuel+1))):
    ∀ i≤fuel,marks ((clockHead+1)+Int.ofNat i)=some (decide (i<fuel)) :=by
  intro i hi
  have next:=chart (i+1) (by omega)
  have addr : (clockHead+1)+Int.ofNat i=clockHead+Int.ofNat (i+1):=by
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
    omega
  rw [addr,next]
  by_cases more : i<fuel
  · have more' : i+1<fuel+1:=by omega
    simp [more,more']
  · have more' : ¬i+1<fuel+1:=by omega
    simp [more,more']

/-- Exact physical realization of the primitive unary clock
semantics on one additional actual ordinary work tape. Every one of
the measured paid interpreter instructions is a true old physical
row, executed synchronously with a one-cell right clock move.
There is exactly one extra final stationary decision/timeout row.
All interpreter tapes, actual heads, and the entire mark tape
at the reached endpoint are recovered exactly.

This theorem consumes the real initial unary mark chart, not an
assumed clock-producing machine. -/
theorem texHierarchySameAlphabetPhysicalClockMeasuredMaterial {p : Nat} {Q : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q (Option Bool)) (answer : Q→Option Bool)
    (fuel : Nat) (c : TexHierarchyOrdinaryConfigurationMaterial p Q (Option Bool)) (marks : Int→Option Bool) (clockHead : Int)
    (chart : ∀ i≤fuel,marks (clockHead+Int.ofNat i)=some (decide (i<fuel))):
    let r:=texHierarchyPrimitiveClockMaterial (texHierarchyOrdinaryStepMaterial T) (fun x=>answer x.state) fuel c
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchySameAlphabetClockedPhysicalTableMaterial T answer))
      (r.paid+1) (texHierarchySameAlphabetClockedPhysicalLiftMaterial c marks clockHead)=
      texHierarchySameAlphabetClockedPhysicalFinishMaterial r.finish marks (clockHead+Int.ofNat r.paid)
        (texHierarchyClockVerdictMaterial r.decision) :=by
  induction fuel generalizing c clockHead with
  | zero=>
    have empty : marks clockHead=some false:=by simpa using chart 0 (by omega)
    simpa [texHierarchyPrimitiveClockMaterial,texHierarchyPrimitiveRunMaterial,texHierarchyClockVerdictMaterial] using
      texHierarchySameAlphabetClockedPhysicalTimeoutStepMaterial T answer c marks clockHead empty
  | succ fuel ih=>
    have mark : marks clockHead=some true:=by simpa using chart 0 (by omega)
    cases decided : answer c.state with
    | some b=>
      simpa [texHierarchyPrimitiveClockMaterial,decided,texHierarchyPrimitiveRunMaterial,texHierarchyClockVerdictMaterial] using
        texHierarchySameAlphabetClockedPhysicalDecisionStepMaterial T answer c marks clockHead b mark decided
    | none=>
      let c1:=texHierarchyOrdinaryStepMaterial T c
      let prior:=texHierarchyPrimitiveClockMaterial (texHierarchyOrdinaryStepMaterial T) (fun x=>answer x.state) fuel c1
      have nextChart:=texHierarchySameAlphabetPhysicalClockChartShiftMaterial marks clockHead fuel chart
      have previous:=ih c1 (clockHead+1) nextChart
      have live:=texHierarchySameAlphabetClockedPhysicalLiveStepMaterial T answer c marks clockHead mark decided
      simp only [texHierarchyPrimitiveClockMaterial,decided]
      change texHierarchyPrimitiveRunMaterial
        (texHierarchyOrdinaryStepMaterial (texHierarchySameAlphabetClockedPhysicalTableMaterial T answer))
        ((prior.paid+1)+1) (texHierarchySameAlphabetClockedPhysicalLiftMaterial c marks clockHead)=
        texHierarchySameAlphabetClockedPhysicalFinishMaterial prior.finish marks (clockHead+Int.ofNat (prior.paid+1))
          (texHierarchyClockVerdictMaterial prior.decision)
      rw [texHierarchyPrimitiveRunMaterial,live]
      have addr : clockHead+Int.ofNat (prior.paid+1)=(clockHead+1)+Int.ofNat prior.paid:=by
        simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
        omega
      rw [addr]
      exact previous

/-- Under the actual supplied mark chart the extra physical clock
takes at most fuel+1 physical rows, including its final terminal
row, no matter how costly parsing or initialization might otherwise
have been. -/
theorem texHierarchySameAlphabetPhysicalClockMeasuredBoundMaterial {p : Nat} {Q : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q (Option Bool)) (answer : Q→Option Bool)
    (fuel : Nat) (c : TexHierarchyOrdinaryConfigurationMaterial p Q (Option Bool)) (marks : Int→Option Bool) (clockHead : Int)
    (chart : ∀ i≤fuel,marks (clockHead+Int.ofNat i)=some (decide (i<fuel))):
    let r:=texHierarchyPrimitiveClockMaterial (texHierarchyOrdinaryStepMaterial T) (fun x=>answer x.state) fuel c
    r.paid+1≤fuel+1 ∧
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchySameAlphabetClockedPhysicalTableMaterial T answer))
      (r.paid+1) (texHierarchySameAlphabetClockedPhysicalLiftMaterial c marks clockHead)=
      texHierarchySameAlphabetClockedPhysicalFinishMaterial r.finish marks (clockHead+Int.ofNat r.paid)
        (texHierarchyClockVerdictMaterial r.decision) :=by
  intro r
  have bill:=(texHierarchyPrimitiveClockExactMaterial (texHierarchyOrdinaryStepMaterial T) (fun x=>answer x.state) fuel c).1
  exact ⟨Nat.succ_le_succ bill,texHierarchySameAlphabetPhysicalClockMeasuredMaterial T answer fuel c marks clockHead chart⟩

end TwoTapes.Physical.Preparation
