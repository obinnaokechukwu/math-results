module
public import WindowTexOriginalHierarchyPhysicalUnaryHomeMeasuredMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryHomeFirstMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Reset a selected actual unary head which has moved n cells
from a known physical left start. The forward mark chart and
independent blank sentinel imply the reverse chart, including
the zero-length case. This is a real paid n+2 physical run. -/
theorem texHierarchyPhysicalUnaryHomeChartMaterial {p : Nat} (i0 : Fin p) (n : Nat) (start : Int)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool))
    (mode : c.state=0) (atRight : c.heads i0=start+Int.ofNat n)
    (marks : ∀ j<n,c.tape (i0,start+Int.ofNat j)=some true)
    (sentinel : c.tape (i0,start-1)=none):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryHomeTableMaterial i0)) (n+2) c
    out.state=2 ∧ out.heads i0=start ∧ (∀ i,i≠i0 → out.heads i=c.heads i) ∧ out.tape=c.tape ∧
    (∀ t<n+2,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryHomeTableMaterial i0)) t c).state≠2) :=by
  intro out
  have reverse : ∀ j<n,c.tape (i0,c.heads i0-1-Int.ofNat j)=some true:=by
    intro j hj
    rw [atRight]
    have below : n-1-j<n:=by omega
    have idx : n-1-j+1+j=n:=by omega
    have castEq:=congrArg Int.ofNat idx
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] at castEq
    have address : start+Int.ofNat n-1-Int.ofNat j=start+Int.ofNat (n-1-j):=by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [address]
    exact marks (n-1-j) below
  have home : c.tape (i0,c.heads i0-1-Int.ofNat n)=none:=by
    rw [atRight]
    have address : start+Int.ofNat n-1-Int.ofNat n=start-1:=by omega
    rw [address]
    exact sentinel
  obtain ⟨done,head,parked,echo⟩:=texHierarchyPhysicalUnaryHomeMeasuredMaterial i0 n c mode reverse home
  refine ⟨done,?_,parked,echo,?_⟩
  · rw [head,atRight]
    omega
  · intro t ht reached
    have live:=texHierarchyPhysicalUnaryHomeFirstMaterial i0 n c mode reverse t ht
    rcases live with eq|eq
    · exact (by decide : (0:Fin 4)≠2) (eq.symm.trans reached)
    · exact (by decide : (1:Fin 4)≠2) (eq.symm.trans reached)

end TwoTapes.Physical.Preparation
