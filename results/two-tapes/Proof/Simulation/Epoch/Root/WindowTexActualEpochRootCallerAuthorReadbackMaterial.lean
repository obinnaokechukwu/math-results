module
public import WindowTexActualEpochRootCallerAuthorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Readback of the already verified two paid root caller author
rows. The actual written word (not the caller code alone) has
both independent header endpoint bits and token false; this is
needed by the next genuine header growth. No extra tick or new
physical execution is introduced. -/
theorem texActualEpochRootCallerAuthorReadbackMaterial {a b r : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r)
    (c : Configuration 3 a (r*UnitRulerB (TexChildHeaderAlphabet b))) (entry : c.state=0) :
    let T:=texActualEpochRootCallerAuthorTableMaterial (a:=a) hb hr gr
    let R:=run T c
    let out:=R 2
    let z:=c.headB-1
    let H:=texChildHeaderPackedWriter hb
    out.tapeB z=texActualEpochRootCallerPutMaterial hb hr gr (c.tapeB z) ∧
    texActualLaneGuideCallerCode gr (out.tapeB z)=0 ∧
    H.token (unitRulerOld hr (stationarySlotOld gr (out.tapeB z)))=false ∧
    H.first (unitRulerOld hr (stationarySlotOld gr (out.tapeB z)))=false ∧
    H.last (unitRulerOld hr (stationarySlotOld gr (out.tapeB z)))=false :=by
  intro T R out z H
  let put:=texActualEpochRootCallerPutMaterial hb hr gr (c.tapeB z)
  let patched:=overwrite c.tapeB z put
  have echo {n : Nat} (w : Int → Fin n) (i : Int) : overwrite w i (w i)=w :=by
    funext j
    by_cases eq:j=i <;> simp [overwrite,eq]
  have one : R 1=⟨1,c.tapeA,c.tapeB,c.headA,z⟩ :=by
    change step T c=_
    have row : T c.state (c.tapeA c.headA) (c.tapeB c.headB)=⟨1,c.tapeA c.headA,c.tapeB c.headB,.stay,.left⟩ :=by rw [entry]; rfl
    unfold step
    rw [row]
    change (⟨1,overwrite c.tapeA c.headA (c.tapeA c.headA),overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+0,c.headB+(-1)⟩ : Configuration 3 a (r*UnitRulerB (TexChildHeaderAlphabet b)))=_
    rw [echo,echo,Int.add_zero,←Int.sub_eq_add_neg]
  have two : R 2=⟨2,c.tapeA,patched,c.headA,c.headB⟩ :=by
    change step T (R 1)=_
    rw [one]
    have row : T (1:Fin 3) (c.tapeA c.headA) (c.tapeB z)=⟨2,c.tapeA c.headA,put,.stay,.right⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨2,overwrite c.tapeA c.headA (c.tapeA c.headA),patched,c.headA+0,z+1⟩ : Configuration 3 a (r*UnitRulerB (TexChildHeaderAlphabet b)))=_
    have homeDate : z+1=c.headB :=by dsimp [z]; omega
    rw [echo,Int.add_zero,homeDate]
  have outEq : out=⟨2,c.tapeA,patched,c.headA,c.headB⟩ :=two
  have written : patched z=put :=ite_eq_left rfl
  have actual : out.tapeB z=put :=by rw [outEq]; exact written
  have f:=texActualEpochRootCallerPutFieldsMaterial hb hr gr (c.tapeB z)
  refine ⟨actual,?_,?_,?_,?_⟩
  · rw [actual]; exact f.1
  · rw [actual]; exact f.2.1
  · rw [actual]; exact f.2.2.1
  · rw [actual]; exact f.2.2.2.1

end TwoTapes.Physical.Preparation
