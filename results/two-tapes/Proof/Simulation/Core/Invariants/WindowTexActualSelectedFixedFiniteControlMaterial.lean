module
public import WindowTexActualEpochFixedUnitBankMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The three original physical command directions, not any runtime
head address or command history. -/
def texActualOriginalMotionFinEquivMaterial : TwoTapes.StagedDecoder.Motion≃Fin 3 where
  toFun
    | .left=>0
    | .stay=>1
    | .right=>2
  invFun i:=if i=0 then .left else if i=1 then .stay else .right
  left_inv x:=by cases x <;> rfl
  right_inv i:=by
    have h:=i.isLt
    have values : i.val=0∨i.val=1∨i.val=2:=by omega
    rcases values with a|a|a
    · have eq : i=(0:Fin 3):=Fin.ext a
      rw [eq]
      rfl
    · have eq : i=(1:Fin 3):=Fin.ext a
      rw [eq]
      rfl
    · have eq : i=(2:Fin 3):=Fin.ext a
      rw [eq]
      rfl

/-- The only held input in the literal unit writer is one
parallel command. Its finite code is independent of the date. -/
def texActualFixedParallelActionFinEquivMaterial (k g : Nat) :
    OriginalPaperParallelAction k (Fin g)≃Fin ((g*3)^k):=
  let e : (Fin g×TwoTapes.StagedDecoder.Motion)≃Fin (g*3):=
    (Equiv.prodCongr (Equiv.refl (Fin g)) texActualOriginalMotionFinEquivMaterial).trans finProdFinEquiv
  let words : OriginalPaperParallelAction k (Fin g)≃(Fin k→Fin (g*3)):=
    { toFun:=fun w j=>e (w j)
      invFun:=fun w j=>e.symm (w j)
      left_inv:=fun w=>funext fun j=>e.symm_apply_apply (w j)
      right_inv:=fun w=>funext fun j=>e.apply_symm_apply (w j) }
  words.trans (finFunctionFinEquiv (m:=g*3) (n:=k))

abbrev TexActualFixedPortCarrierMaterial (u v k g : Nat):=
  (Fin u×Fin v)⊕((Fin u×Fin v)⊕((Fin u×Fin v)⊕
    ((Fin u×Fin v)×OriginalPaperParallelAction k (Fin g))))

def texActualFixedPortStateCarrierEquivMaterial (u v k g : Nat) :
    TexUnitOriginalPortState u v k g≃TexActualFixedPortCarrierMaterial u v k g where
  toFun
    | .old p ctrl=>.inl (p,ctrl)
    | .reportDue p ctrl=>.inr (.inl (p,ctrl))
    | .commandDue p ctrl=>.inr (.inr (.inl (p,ctrl)))
    | .writing p ctrl cmd=>.inr (.inr (.inr ((p,ctrl),cmd)))
  invFun
    | .inl (p,ctrl)=>.old p ctrl
    | .inr (.inl (p,ctrl))=>.reportDue p ctrl
    | .inr (.inr (.inl (p,ctrl)))=>.commandDue p ctrl
    | .inr (.inr (.inr ((p,ctrl),cmd)))=>.writing p ctrl cmd
  left_inv x:=by cases x <;> rfl
  right_inv x:=by
    rcases x with ⟨p,ctrl⟩|x
    · rfl
    · rcases x with ⟨p,ctrl⟩|x
      · rfl
      · rcases x with ⟨p,ctrl⟩|⟨⟨p,ctrl⟩,cmd⟩
        · rfl
        · rfl

def texActualFixedPortControlWidthMaterial (u v k g : Nat):Nat:=
  u*v+(u*v+(u*v+(u*v)*((g*3)^k)))

/-- Explicit finite enumeration of all five-record old, report,
accept and write controls, including every command and every
unreachable finite-control combination. -/
def texActualFixedPortControlFinEquivMaterial (u v k g : Nat) :
    TexUnitOriginalPortState u v k g≃Fin (texActualFixedPortControlWidthMaterial u v k g):=
  let pair : (Fin u×Fin v)≃Fin (u*v):=finProdFinEquiv
  let held : ((Fin u×Fin v)×OriginalPaperParallelAction k (Fin g))≃Fin ((u*v)*((g*3)^k)):=
    (Equiv.prodCongr pair (texActualFixedParallelActionFinEquivMaterial k g)).trans finProdFinEquiv
  let carriers : TexActualFixedPortCarrierMaterial u v k g≃Fin (texActualFixedPortControlWidthMaterial u v k g):=
    (Equiv.sumCongr pair
      ((Equiv.sumCongr pair ((Equiv.sumCongr pair held).trans finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv
  (texActualFixedPortStateCarrierEquivMaterial u v k g).trans carriers

def texActualFixedMountedControlWidthMaterial (u v k g : Nat):Nat:=
  u*v+texActualFixedPortControlWidthMaterial u v k g

def texActualFixedMountedControlFinEquivMaterial (u v k g : Nat) :
    TexUnitMountedControl u v k g≃Fin (texActualFixedMountedControlWidthMaterial u v k g):=
  (Equiv.sumCongr finProdFinEquiv (texActualFixedPortControlFinEquivMaterial u v k g)).trans finSumFinEquiv

def texActualFixedSplitControlWidthMaterial (q u v k g : Nat):Nat:=
  q*v+texActualFixedMountedControlWidthMaterial u v k g

def texActualFixedSplitControlFinEquivMaterial (q u v k g : Nat) :
    TexUnitSplitControl q u v k g≃Fin (texActualFixedSplitControlWidthMaterial q u v k g):=
  (Equiv.sumCongr finProdFinEquiv (texActualFixedMountedControlFinEquivMaterial u v k g)).trans finSumFinEquiv

def texActualOriginalDriverPhaseSumEquivMaterial (Q : Type) :
    OriginalPaperPreDriverPhase Q≃Q⊕Q where
  toFun
    | .working q=>.inl q
    | .inputReady q=>.inr q
  invFun
    | .inl q=>.working q
    | .inr q=>.inputReady q
  left_inv x:=by cases x <;> rfl
  right_inv x:=by cases x <;> rfl

/-- The final literal selected original pre-driver control belongs
to one fixed finite alphabet. The chosen reader bank contains exactly
10*b^5+1 modes, the old controller q is fixed before the command
stream, and the virtual marker is Fin 1. No numerical horizon, date,
cursor or extent of the input is part of this control. -/
def texActualSelectedFixedDriverControlFinEquivMaterial (q b k g : Nat) :
    OriginalPaperPreDriverPhase (TexUnitSplitControl q (10*b^5+1) 1 k g)≃
      Fin (texActualFixedSplitControlWidthMaterial q (10*b^5+1) 1 k g+
        texActualFixedSplitControlWidthMaterial q (10*b^5+1) 1 k g):=
  let e:=texActualFixedSplitControlFinEquivMaterial q (10*b^5+1) 1 k g
  (texActualOriginalDriverPhaseSumEquivMaterial _).trans ((Equiv.sumCongr e e).trans finSumFinEquiv)

/-- The actual two physical word tags are finite too; they are not
metadata stored outside the physical tapes. -/
def texActualSelectedFixedTapeWordFinEquivMaterial (a b : Nat):TexTwoTapeOriginalWord a b≃Fin (a+b):=
  finSumFinEquiv

end TwoTapes.Physical.Preparation
