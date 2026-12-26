module
public import WindowTexActualFixedLanePrefixMeasuredMaterial
public import WindowTexActualEitherTerminalOldOtherRowMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- First fixed lane's ordinary row survives every literal append
of a later measured lane. Its finite state remains at the same
zero-based location. Neither of its actual first exit rows is
asserted ordinary. -/
theorem texActualFixedLanePrefixFirstOtherRowMaterial {k q a b : Nat}
    (banks : Fin k→Table q a b) (g0 g1 launch : Fin q) (hk : 0<k)
    (n : Nat) (hn : n<k) (i : Fin q) (x : Fin a) (y : Fin b) (off0 : i≠g0) (off1 : i≠g1) :
    let mode:=fun j : Fin q=> (⟨j.val,j.isLt.trans_le (by
      have h:=Nat.mul_le_mul_left q (show 1≤n+1 by omega)
      simpa only [Nat.mul_one] using h)⟩ : Fin (q*(n+1)))
    let row:=banks ⟨0,hk⟩ i x y
    texActualFixedLanePrefixTableMaterial banks g0 g1 launch n hn (mode i) x y=
      ⟨mode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ :=by
  induction n with
  | zero=>
    intro mode row
    have atI : (⟨(mode i).val,by have h:=i.isLt; exact h⟩ : Fin q)=i:=Fin.ext rfl
    unfold texActualFixedLanePrefixTableMaterial
    rw [atI]
    change (⟨phaseSpliceNewMode (q*0) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ : Instruction (q*(0+1)) a b)=_
    have eq : phaseSpliceNewMode (q*0) row.state=mode row.state:=by
      apply Fin.ext
      change q*0+row.state.val=row.state.val
      simp only [Nat.mul_zero,Nat.zero_add]
    rw [eq]
  | succ n ih=>
    intro mode row
    have hn0 : n<k:=by omega
    let old:=texActualFixedLanePrefixTableMaterial banks g0 g1 launch n hn0
    let next:=banks ⟨n+1,hn⟩
    let oldMode (j : Fin q) : Fin (q*(n+1)):=⟨j.val,j.isLt.trans_le (by
      have h:=Nat.mul_le_mul_left q (show 1≤n+1 by omega)
      simpa only [Nat.mul_one] using h)⟩
    have atI : phaseSpliceOldMode q (oldMode i)=mode i:=Fin.ext rfl
    have other (g : Fin q) (neq : i≠g) : oldMode i≠phaseSpliceNewMode (q*n) g:=by
      intro eq
      have vals:=congrArg Fin.val eq
      change i.val=q*n+g.val at vals
      cases n with
      | zero=>apply neq; apply Fin.ext; simpa only [Nat.mul_zero,Nat.zero_add] using vals
      | succ n=>
        have bound : q≤q*(n+1):=by
          have h:=Nat.mul_le_mul_left q (show 1≤n+1 by omega)
          simpa only [Nat.mul_one] using h
        have h:=i.isLt
        omega
    have step:=texActualEitherTerminalOldOtherRowMaterial old next (phaseSpliceNewMode (q*n) g0) (phaseSpliceNewMode (q*n) g1)
      launch (oldMode i) x y (other g0 off0) (other g1 off1)
    have previous : old (oldMode i) x y=⟨oldMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩:=ih hn0
    change texActualEitherTerminalSpliceMaterial old next (phaseSpliceNewMode (q*n) g0) (phaseSpliceNewMode (q*n) g1)
      launch (mode i) x y=_
    rw [←atI]
    rw [show old (oldMode i) x y=⟨oldMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ from previous] at step
    exact step

end TwoTapes.Physical.Preparation
