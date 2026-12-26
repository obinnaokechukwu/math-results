module
public import WindowTexOriginalHierarchyPhysicalUnaryCompareMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Every strict prefix of the measured unary comparison is genuinely
live. This prevents a finite-control splice on equality/inequality
from activating before the actual paid delimiter row. -/
theorem texHierarchyPhysicalUnaryCompareFirstMaterial (n m : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (live : c.state=0∨c.state=1)
    (left : TexHierarchyUnaryCompareChartMaterial c 0 n)
    (right : TexHierarchyUnaryCompareChartMaterial c 1 m)
    (t : Nat) (within : t≤max n m):
    let reached:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryCompareTableMaterial) t c
    reached.state=0∨reached.state=1 :=by
  cases t with
  | zero=>exact live
  | succ t=>
    have nonempty : ¬(n=0∧m=0):=by
      rintro ⟨rfl,rfl⟩
      simp at within
    let c1:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryCompareTableMaterial c
    obtain ⟨state,head0,head1,tape⟩:=texHierarchyPhysicalUnaryCompareBitStepMaterial c live
      (decide (0<n)) (decide (0<m)) (texHierarchyUnaryCompareChartHeadMaterial c 0 n left)
      (texHierarchyUnaryCompareChartHeadMaterial c 1 m right)
    have stateEq : c1.state=(if 0<n∧0<m then c.state else 1):=by
      by_cases hn : 0<n <;> by_cases hm : 0<m
      · simpa [hn,hm] using state
      · simpa [hn,hm] using state
      · simpa [hn,hm] using state
      · exact False.elim (nonempty (by omega))
    have h0 : c1.heads 0=c.heads 0+(if 0<n then 1 else 0):=by simpa using head0
    have h1 : c1.heads 1=c.heads 1+(if 0<m then 1 else 0):=by simpa using head1
    have live1 : c1.state=0∨c1.state=1:=by
      rw [stateEq]
      by_cases both : 0<n∧0<m
      · rw [ite_eq_left both];exact live
      · rw [ite_eq_right both];exact Or.inr rfl
    have left1:=texHierarchyUnaryCompareChartAdvanceMaterial c c1 0 n left h0 tape
    have right1:=texHierarchyUnaryCompareChartAdvanceMaterial c c1 1 m right h1 tape
    have maxDec : max n m=max (n-1) (m-1)+1:=by
      cases n <;> cases m <;> simp [Nat.succ_max_succ] at nonempty ⊢
    have bound : t≤max (n-1) (m-1):=by omega
    exact texHierarchyPhysicalUnaryCompareFirstMaterial (n-1) (m-1) c1 live1 left1 right1 t bound
termination_by t
decreasing_by omega

end TwoTapes.Physical.Preparation
