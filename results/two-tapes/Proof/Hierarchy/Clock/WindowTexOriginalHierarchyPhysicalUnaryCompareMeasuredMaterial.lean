module
public import WindowTexOriginalHierarchyPhysicalUnaryCompareRowsMaterial
public import WindowTexOriginalHierarchyPrimitiveClockMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

def TexHierarchyUnaryCompareChartMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool)) (i : Fin 2) (n : Nat):Prop:=
  (∀ j<n,c.tape (i,c.heads i+Int.ofNat j)=some true) ∧ c.tape (i,c.heads i+Int.ofNat n)=some false

theorem texHierarchyUnaryCompareChartHeadMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool)) (i : Fin 2) (n : Nat)
    (chart : TexHierarchyUnaryCompareChartMaterial c i n):
    c.tape (i,c.heads i)=some (decide (0<n)) :=by
  cases n with
  | zero=>simpa using chart.2
  | succ n=>simpa using chart.1 0 (Nat.zero_lt_succ _)

/-- After the actual one-or-zero head movement, exactly one unary
mark has been consumed if one was available. The remaining chart
is on the same untouched tape, at its reached head. -/
theorem texHierarchyUnaryCompareChartAdvanceMaterial
    (c next : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (i : Fin 2) (n : Nat) (chart : TexHierarchyUnaryCompareChartMaterial c i n)
    (head : next.heads i=c.heads i+(if 0<n then 1 else 0)) (tape : next.tape=c.tape):
    TexHierarchyUnaryCompareChartMaterial next i (n-1) :=by
  cases n with
  | zero=>
    have same : next.heads i=c.heads i:=by simpa using head
    exact ⟨fun j impossible=>False.elim (Nat.not_lt_zero j impossible),by rw [tape,same];exact chart.2⟩
  | succ n=>
    have advance : next.heads i=c.heads i+1:=by simpa using head
    refine ⟨?_,?_⟩
    · intro j hj
      rw [tape,advance]
      have addr : c.heads i+1+Int.ofNat j=c.heads i+Int.ofNat (j+1):=by
        simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one];omega
      rw [addr]
      exact chart.1 (j+1) (by omega)
    · rw [tape,advance]
      have addr : c.heads i+1+Int.ofNat (n+1-1)=c.heads i+Int.ofNat (n+1):=by
        rw [Nat.add_sub_cancel]
        simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one];omega
      rw [addr]
      exact chart.2

/-- Complete actual unary comparison of two finite key fields.
Both delimiters are reached after precisely max(n,m)+1 physical
ticks (the final paid row sees both delimiters). All physical
tape cells are echoed. Equality is the actual terminal control,
not an arithmetical decision made by the finite controller. -/
theorem texHierarchyPhysicalUnaryCompareMeasuredMaterial (n m : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (live : c.state=0∨c.state=1)
    (left : TexHierarchyUnaryCompareChartMaterial c 0 n) (right : TexHierarchyUnaryCompareChartMaterial c 1 m):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryCompareTableMaterial) (max n m+1) c
    out.state=(if c.state=0 ∧ n=m then 2 else 3) ∧
    out.heads 0=c.heads 0+Int.ofNat n ∧ out.heads 1=c.heads 1+Int.ofNat m ∧ out.tape=c.tape :=by
  intro out
  by_cases empty : n=0∧m=0
  · obtain ⟨hn,hm⟩:=empty
    subst n
    subst m
    have leftRead : c.tape (0,c.heads 0)=some false:=by simpa using left.2
    have rightRead : c.tape (1,c.heads 1)=some false:=by simpa using right.2
    have actual:=texHierarchyPhysicalUnaryCompareBitStepMaterial c live false false leftRead rightRead
    simpa [out,texHierarchyPrimitiveRunMaterial] using actual
  · let c1:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryCompareTableMaterial c
    obtain ⟨state,head0,head1,tape⟩:=texHierarchyPhysicalUnaryCompareBitStepMaterial c live
      (decide (0<n)) (decide (0<m)) (texHierarchyUnaryCompareChartHeadMaterial c 0 n left)
      (texHierarchyUnaryCompareChartHeadMaterial c 1 m right)
    have stateEq : c1.state=(if 0<n∧0<m then c.state else 1):=by
      by_cases hn : 0<n <;> by_cases hm : 0<m
      · simpa [hn,hm] using state
      · simpa [hn,hm] using state
      · simpa [hn,hm] using state
      · exact False.elim (empty (by omega))
    have h0 : c1.heads 0=c.heads 0+(if 0<n then 1 else 0):=by simpa using head0
    have h1 : c1.heads 1=c.heads 1+(if 0<m then 1 else 0):=by simpa using head1
    have live1 : c1.state=0∨c1.state=1:=by
      rw [stateEq]
      by_cases both : 0<n∧0<m
      · rw [ite_eq_left both];exact live
      · rw [ite_eq_right both];exact Or.inr rfl
    have left1:=texHierarchyUnaryCompareChartAdvanceMaterial c c1 0 n left h0 tape
    have right1:=texHierarchyUnaryCompareChartAdvanceMaterial c c1 1 m right h1 tape
    have previous:=texHierarchyPhysicalUnaryCompareMeasuredMaterial (n-1) (m-1) c1 live1 left1 right1
    have maxDec : max n m=max (n-1) (m-1)+1:=by
      cases n <;> cases m <;> simp [Nat.succ_max_succ] at empty ⊢
    have same : out=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryCompareTableMaterial)
        (max (n-1) (m-1)+1) c1:=by
      unfold out
      rw [maxDec]
      rfl
    rw [same]
    obtain ⟨done,final0,final1,finalTape⟩:=previous
    refine ⟨?_,?_,?_,finalTape.trans tape⟩
    · rw [done,stateEq]
      by_cases hn : 0<n <;> by_cases hm : 0<m
      · have equal : (n-1=m-1)↔n=m:=by omega
        simp [hn,hm,equal]
      · have unequal : n≠m:=by omega
        simp [hn,hm,unequal]
      · have unequal : n≠m:=by omega
        simp [hn,hm,unequal]
      · exact False.elim (empty (by omega))
    · rw [final0,h0]
      by_cases hn : 0<n
      · have castEq : Int.ofNat (n-1)+1=Int.ofNat n:=by
          have sameNat : (n-1)+1=n:=by omega
          exact (Int.natCast_add (n-1) 1).symm.trans (congrArg Int.ofNat sameNat)
        rw [ite_eq_left hn]
        omega
      · have zero : n=0:=by omega
        simp [zero]
    · rw [final1,h1]
      by_cases hm : 0<m
      · have castEq : Int.ofNat (m-1)+1=Int.ofNat m:=by
          have sameNat : (m-1)+1=m:=by omega
          exact (Int.natCast_add (m-1) 1).symm.trans (congrArg Int.ofNat sameNat)
        rw [ite_eq_left hm]
        omega
      · have zero : m=0:=by omega
        simp [zero]
termination_by n+m
decreasing_by omega

end TwoTapes.Physical.Preparation
