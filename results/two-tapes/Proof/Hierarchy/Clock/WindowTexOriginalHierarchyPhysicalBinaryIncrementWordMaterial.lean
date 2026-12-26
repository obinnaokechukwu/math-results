module
public import WindowTexOriginalHierarchyPhysicalBinaryIncrementMaterial
public import WindowTexOriginalHierarchyBinaryCounterWordFieldsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The finite low-first binary word is physically present at
the actual counter head. Every cell beyond the finite word is
blank, and the independent left sentinel is blank. -/
def TexHierarchyPhysicalBinaryWordChartMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool)) (word : List Bool):Prop:=
  (∀ i : Nat,c.tape (1,c.heads 1+Int.ofNat i)=word[i]?) ∧ c.tape (1,c.heads 1-1)=none

/-- One actual measured unary mark updates the physically loaded
binary word by the proved binary increment. This exports both
the actual input advance and the entire new word chart, including
the blank tail and the independent left sentinel. -/
theorem texHierarchyPhysicalBinaryIncrementWordMaterial
    (word : List Bool) (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (mode : c.state=0) (input : c.tape (0,c.heads 0)=some true)
    (chart : TexHierarchyPhysicalBinaryWordChartMaterial c word):
    let r:=texHierarchyBinaryLowOnesMaterial word
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial) (2*r+3) c
    out.state=0 ∧ out.heads 0=c.heads 0+1 ∧ out.heads 1=c.heads 1 ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧ TexHierarchyPhysicalBinaryWordChartMaterial out (texHierarchyBinaryIncrementMaterial word) :=by
  intro r out
  obtain ⟨read,terminate⟩:=texHierarchyBinaryLowOnesReadMaterial word
  have ones : ∀ j<r,c.tape (1,c.heads 1+Int.ofNat j)=some true:=by
    intro j hj
    rw [chart.1 j]
    exact read j hj
  have stop : c.tape (1,c.heads 1+Int.ofNat r)≠some true:=by
    rw [chart.1 r]
    exact terminate
  obtain ⟨done,h0,h1,source,output⟩:=texHierarchyPhysicalBinaryIncrementMaterial r c mode input ones stop chart.2
  refine ⟨done,h0,h1,source,?_,?_⟩
  · intro i
    rw [h1,output]
    have expected:=texHierarchyBinaryIncrementReadMaterial word i
    change (texHierarchyBinaryIncrementMaterial word)[i]?=
      (if i<r then some false else if i=r then some true else word[i]?) at expected
    rw [expected]
    by_cases equal : i=r
    · have address : c.heads 1+Int.ofNat i=c.heads 1+Int.ofNat r:=by rw [equal]
      have notLt : ¬i<r:=by omega
      rw [ite_eq_left address,ite_eq_right notLt,ite_eq_left equal]
    · have notAddress : c.heads 1+Int.ofNat i≠c.heads 1+Int.ofNat r:=by
        simp only [Int.ofNat_eq_natCast]
        omega
      rw [ite_eq_right notAddress]
      by_cases less : i<r
      · have inside : c.heads 1≤c.heads 1+Int.ofNat i∧c.heads 1+Int.ofNat i<c.heads 1+Int.ofNat r:=by
          simp only [Int.ofNat_eq_natCast]
          omega
        rw [ite_eq_left inside,ite_eq_left less]
      · have outside : ¬(c.heads 1≤c.heads 1+Int.ofNat i∧c.heads 1+Int.ofNat i<c.heads 1+Int.ofNat r):=by
          simp only [Int.ofNat_eq_natCast]
          omega
        rw [ite_eq_right outside,ite_eq_right less,ite_eq_right equal,chart.1 i]
  · rw [h1,output]
    have notAddress : c.heads 1-1≠c.heads 1+Int.ofNat r:=by
      have nonnegative : 0≤Int.ofNat r:=Int.natCast_nonneg r
      omega
    have outside : ¬(c.heads 1≤c.heads 1-1∧c.heads 1-1<c.heads 1+Int.ofNat r):=by omega
    rw [ite_eq_right notAddress,ite_eq_right outside]
    exact chart.2

end TwoTapes.Physical.Preparation
