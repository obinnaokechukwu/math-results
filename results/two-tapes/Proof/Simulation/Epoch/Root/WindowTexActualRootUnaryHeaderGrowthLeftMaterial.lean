module
public import WindowTexActualRootUnaryHeaderGrowthRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual positive exponent scan up to the old first, then
the paid old-first update and the actual new-first author.
The final control is the real return state, not a future row. -/
theorem texActualRootUnaryHeaderGrowthLeftMaterial {a b : Nat} {β : Type}
    (C : TexActualRootHeaderWriterMaterial b β) (c : Configuration 5 a b) (entry : c.state=0)
    (s : Nat) (positive : 0<s)
    (oldChart : ∀ i,0<i → i≤s → let w:=c.tapeB (c.headB-Int.ofNat i);
      C.token w=true ∧ C.first w=decide (i=s) ∧ C.last w=decide (i=1)) :
    let T:=texActualRootUnaryHeaderGrowthTableMaterial C
    let R:=run T c
    let old:=c.headB-Int.ofNat s
    let fresh:=c.headB-Int.ofNat (s+1)
    let B1:=overwrite c.tapeB old (C.put (c.tapeB old) false (C.last (c.tapeB old)))
    let B2:=overwrite B1 fresh (C.put (B1 fresh) true false)
    (∀ i<s,R (1+i)=⟨1,c.tapeA,c.tapeB,c.headA,c.headB-Int.ofNat (i+1)⟩) ∧
    R (1+s)=⟨2,c.tapeA,B1,c.headA,fresh⟩ ∧
    R (s+2)=⟨3,c.tapeA,B2,c.headA,old⟩ :=by
  intro T R old fresh B1 B2
  have start : c=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩:=by
    cases c
    simp_all
  have first : R 1=⟨1,c.tapeA,c.tapeB,c.headA,c.headB-1⟩:=by
    change step T c=_
    rw [start]
    exact texActualRootUnaryHeaderGrowthStartRowMaterial C c.tapeA c.tapeB c.headA c.headB
  have live (i : Nat) (hi : i<s) : R (1+i)=⟨1,c.tapeA,c.tapeB,c.headA,c.headB-Int.ofNat (i+1)⟩ :=by
    induction i with
    | zero => exact first
    | succ i ih =>
      have small : i<s:=by omega
      have cur:=oldChart (i+1) (by omega) (by omega)
      have interior : C.first (c.tapeB (c.headB-Int.ofNat (i+1)))=false:=
        cur.2.1.trans (decide_eq_false_iff_not.mpr (by omega))
      have row:=texActualRootUnaryHeaderGrowthLeftRowMaterial C c.tapeA c.tapeB c.headA (c.headB-Int.ofNat (i+1)) cur.1 interior
      change step T (R (1+i))=_
      rw [ih small,row]
      have addr : c.headB-Int.ofNat (i+1)-1=c.headB-Int.ofNat (i+1+1) :=by
        rw [show Int.ofNat (i+1+1)=Int.ofNat (i+1)+Int.ofNat 1 from Int.natCast_add _ _,show Int.ofNat 1=(1:Int) from rfl]
        omega
      rw [addr]
  have lastIndex : s-1+1=s:=by omega
  have lastLive:=live (s-1) (by omega)
  rw [lastIndex] at lastLive
  have cur:=oldChart s positive (Nat.le_refl _)
  have atFirst : C.first (c.tapeB old)=true:=cur.2.1.trans (decide_eq_true_eq.mpr rfl)
  have oldStep:=texActualRootUnaryHeaderGrowthFirstRowMaterial C c.tapeA c.tapeB c.headA old cur.1 atFirst
  have oldAddr : old-1=fresh :=by
    change c.headB-Int.ofNat s-1=c.headB-Int.ofNat (s+1)
    rw [show Int.ofNat (s+1)=Int.ofNat s+Int.ofNat 1 from Int.natCast_add _ _,show Int.ofNat 1=(1:Int) from rfl]
    omega
  have crossed : R (1+s)=⟨2,c.tapeA,B1,c.headA,fresh⟩ :=by
    have clock : 1+s=(1+(s-1))+1:=by omega
    rw [clock]
    change step T (R (1+(s-1)))=_
    rw [lastLive]
    change step T (⟨1,c.tapeA,c.tapeB,c.headA,old⟩ : Configuration 5 a b)=_
    rw [oldStep,oldAddr]
  have newAddr : fresh+1=old:=by
    change c.headB-Int.ofNat (s+1)+1=c.headB-Int.ofNat s
    rw [show Int.ofNat (s+1)=Int.ofNat s+Int.ofNat 1 from Int.natCast_add _ _,show Int.ofNat 1=(1:Int) from rfl]
    omega
  have authored : R (s+2)=⟨3,c.tapeA,B2,c.headA,old⟩ :=by
    have clock : s+2=(1+s)+1:=by omega
    rw [clock]
    change step T (R (1+s))=_
    rw [crossed,texActualRootUnaryHeaderGrowthAuthorRowMaterial,newAddr]
  exact ⟨live,crossed,authored⟩

end TwoTapes.Physical.Preparation
