module
public import WindowTexOriginalHierarchyPhysicalDiagonalPhaseRunMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual ordinary cold input for the one fixed 26-tape D.
No unary length, width, description, marks or simulated
work tape is preinitialized. -/
def texHierarchyPhysicalDiagonalColdMaterial (bits : List Bool):
    TexHierarchyOrdinaryConfigurationMaterial 26 (Fin 2⊕TexHierarchyPhysicalDiagonalPhaseControlMaterial) (Option Bool):=
  ⟨.inl 0,fun _=>0,fun z=>if z.1=0 ∧ 0≤z.2 then bits[z.2.toNat]? else none⟩

def texHierarchyPhysicalDiagonalBudgetMaterial (n : Nat):Nat :=
  500012*(n*texHierarchyClockLambdaMaterial n)+2

/-- Total actual ordinary D execution for every binary word,
including empty and arbitrary invalid or nonhalting encodings.
The physical clock bounds the entire parser/initializer/
interpreter, so there is no cost depending on the description
in this uniform bound. -/
theorem texHierarchyPhysicalDiagonalColdTotalMaterial (bits : List Bool):
    ∃ paid≤texHierarchyPhysicalDiagonalBudgetMaterial bits.length,∃ verdict,
      texHierarchyPhysicalDiagonalAnswerMaterial
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial)
          paid (texHierarchyPhysicalDiagonalColdMaterial bits)).state=some verdict:=by
  let c:=texHierarchyPhysicalDiagonalColdMaterial bits
  by_cases empty : bits.length=0
  · have bitsEmpty : bits=[]:=by
      cases bits with
      | nil=>rfl
      | cons a tail=>simp at empty
    refine ⟨1,?_,false,?_⟩
    · unfold texHierarchyPhysicalDiagonalBudgetMaterial;omega
    · subst bits
      rfl
  · let n:=bits.length
    have positive : 0<n:=by dsimp [n];omega
    let raw : TexHierarchyOrdinaryConfigurationMaterial 26 (Fin 4) (Option Bool):=⟨0,c.heads,c.tape⟩
    have loaded : ∀ i,(hi:i<n) → raw.tape (0,raw.heads 0+Int.ofNat i)=some (bits[i]'(show i<bits.length from hi)):=by
      intro i hi
      change (if (0:Fin 26)=0 ∧ 0≤(0+Int.ofNat i) then bits[(0+Int.ofNat i).toNat]? else none)=some bits[i]
      rw [Int.zero_add]
      have h : 0≤Int.ofNat i:=Int.natCast_nonneg _
      rw [ite_eq_left ⟨rfl,h⟩]
      change bits[i]?=some bits[i]
      exact List.getElem?_eq_getElem hi
    have endMark : raw.tape (0,raw.heads 0+Int.ofNat n)=none:=by
      change (if (0:Fin 26)=0 ∧ 0≤(0+Int.ofNat n) then bits[(0+Int.ofNat n).toNat]? else none)=none
      rw [Int.zero_add,ite_eq_left ⟨rfl,Int.natCast_nonneg _⟩]
      change bits[n]?=none
      exact List.getElem?_eq_none (by dsimp [n];omega)
    have home : raw.tape (0,raw.heads 0-1)=none:=rfl
    have cold : ∀ i,i≠0 → ∀ z,raw.tape (i,z)=none:=by
      intro i hi z
      change (if i=0∧0≤z then bits[z.toNat]? else none)=none
      rw [ite_eq_right (fun eq=>hi eq.1)]
    have input : ∀ i<n,raw.tape (0,raw.heads 0+Int.ofNat i)≠none:=by
      intro i hi;rw [loaded i hi];exact Option.some_ne_none _
    let fuel:=n*texHierarchyClockLambdaMaterial n
    let clockPaid:=texHierarchyPhysicalDiagonalClockPaidMaterial n
    let seed : TexHierarchyOrdinaryConfigurationMaterial 26 TexHierarchyPhysicalDiagonalClockControlMaterial (Option Bool):=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl raw)
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalClockBankMaterial) clockPaid seed
    let rigRaw:=texHierarchyPhysicalDiagonalActualRigClockRawMaterial mid
    let r:=texHierarchyPrimitiveClockMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial)
      (fun x=>texHierarchyPhysicalRigUniversalAnswerMaterial x.state) fuel rigRaw
    let paid:=clockPaid+1+(r.paid+1)
    let phaseSeed : TexHierarchyOrdinaryConfigurationMaterial 26 TexHierarchyPhysicalDiagonalPhaseControlMaterial (Option Bool):=
      texHierarchyOrdinaryRetagMaterial Sum.inl seed
    let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalPhaseTableMaterial) paid phaseSeed
    obtain ⟨done,bill,_chart,_h0,_source,_cold⟩:=texHierarchyPhysicalDiagonalPhaseRunMaterial n positive raw rfl input endMark home cold
    have bit0 : c.tape (0,c.heads 0)≠none:=by
      have h:=input 0 positive
      change c.tape (0,c.heads 0+0)≠none at h
      simpa only [Int.add_zero] using h
    have launchRow : texHierarchyPhysicalDiagonalTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨.inr (.inl (.inl (.inl 0))),texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩:=by
      change texHierarchyPhysicalDiagonalTableMaterial (.inl 0) (texHierarchyOrdinaryScanMaterial c)=_
      simp [texHierarchyPhysicalDiagonalTableMaterial,texHierarchyOrdinaryScanMaterial,bit0]
    have launch : texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial c=
      texHierarchyOrdinaryRetagMaterial Sum.inr phaseSeed:=texHierarchyOrdinaryEchoRetagStepMaterial _ c _ launchRow
    have actual : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial)
      (1+paid) c=texHierarchyOrdinaryRetagMaterial Sum.inr final:=by
      rw [texHierarchyPrimitiveRunAppendMaterial]
      change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial) paid
        (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial c)=_
      rw [launch,texHierarchyPhysicalDiagonalPhaseReplayMaterial]
    refine ⟨1+paid,?_,texHierarchyClockVerdictMaterial r.decision,?_⟩
    · have bound : paid≤500011*fuel+1:=bill
      unfold texHierarchyPhysicalDiagonalBudgetMaterial
      change 1+paid≤500012*fuel+2
      omega
    · rw [actual]
      change texHierarchyPhysicalDiagonalAnswerMaterial (.inr final.state)=_
      rw [done]; rfl

end TwoTapes.Physical.Preparation
