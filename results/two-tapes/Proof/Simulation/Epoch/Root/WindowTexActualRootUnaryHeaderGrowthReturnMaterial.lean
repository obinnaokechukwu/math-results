module
public import WindowTexActualRootUnaryHeaderGrowthRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The real paid return rows of the same header-growth table.
They scan the old positive unary stripe rightward and take the
last-marker-producing row into terminal state 4. -/
theorem texActualRootUnaryHeaderGrowthReturnMaterial {a b : Nat} {β : Type}
    (C : TexActualRootHeaderWriterMaterial b β) (c : Configuration 5 a b) (entry : c.state=3)
    (s : Nat) (positive : 0<s)
    (chart : ∀ i<s,C.last (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=s)) :
    let T:=texActualRootUnaryHeaderGrowthTableMaterial C
    let R:=run T c
    (∀ i<s,R i=⟨3,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat i⟩) ∧
    R s=⟨4,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat s⟩ :=by
  intro T R
  have live (i : Nat) (hi : i<s) : R i=⟨3,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat i⟩ :=by
    induction i with
    | zero =>
      change c=⟨3,c.tapeA,c.tapeB,c.headA,c.headB+0⟩
      rw [Int.add_zero]
      cases c
      simp_all
    | succ i ih =>
      have small : i<s:=by omega
      have e : C.last (c.tapeB (c.headB+Int.ofNat i))=false:=
        (chart i small).trans (decide_eq_false_iff_not.mpr (by omega))
      have row:=texActualRootUnaryHeaderGrowthReturnRowMaterial C c.tapeA c.tapeB c.headA (c.headB+Int.ofNat i)
      change step T (R i)=_
      rw [ih small,row,e]
      have addr : c.headB+Int.ofNat i+1=c.headB+Int.ofNat (i+1):=by
        rw [show Int.ofNat (i+1)=Int.ofNat i+Int.ofNat 1 from Int.natCast_add _ _,show Int.ofNat 1=(1:Int) from rfl]
        omega
      rw [addr,ite_eq_right (show ¬false=true from by decide)]
  have hfin : s-1+1=s:=by omega
  have h:=live (s-1) (by omega)
  have e : C.last (c.tapeB (c.headB+Int.ofNat (s-1)))=true:=
    (chart (s-1) (by omega)).trans (decide_eq_true_eq.mpr hfin)
  have row:=texActualRootUnaryHeaderGrowthReturnRowMaterial C c.tapeA c.tapeB c.headA (c.headB+Int.ofNat (s-1))
  refine ⟨live,?_⟩
  have eq : R s=step T (R (s-1)):=(congrArg R hfin.symm).trans (show R (s-1+1)=step T (R (s-1)) from rfl)
  rw [eq,h,row,e]
  have addr : c.headB+Int.ofNat (s-1)+1=c.headB+Int.ofNat s:=by
    have cast : Int.ofNat (s-1+1)=Int.ofNat s:=congrArg Int.ofNat hfin
    rw [show Int.ofNat (s-1+1)=Int.ofNat (s-1)+Int.ofNat 1 from Int.natCast_add _ _,show Int.ofNat 1=(1:Int) from rfl] at cast
    omega
  rw [addr,ite_eq_left (show true=true from rfl)]

end TwoTapes.Physical.Preparation
