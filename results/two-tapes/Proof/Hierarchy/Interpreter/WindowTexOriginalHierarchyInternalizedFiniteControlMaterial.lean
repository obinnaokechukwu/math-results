module
public import WindowTexOriginalHierarchyInternalizedCommandRowsMaterial
public import WindowTexActualSelectedFixedFiniteControlMaterial
public import WindowTexActualFiniteRootLogicalAlphabetChoiceMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- The exact finite internal-control carrier: working physical and
virtual controls; one accepting pair with its single queued command;
or the terminal Boolean verdict. -/
def texHierarchyInternalizedControlCarrierEquivMaterial (Q R : Type) (k g : Nat):
    TexHierarchyInternalizedControlMaterial Q R k g≃(Q×R)⊕(((Q×R)×OriginalPaperParallelAction k (Fin g))⊕Bool) where
  toFun
    | .working q v=>.inl (q,v)
    | .accepting q v cmd=>.inr (.inl ((q,v),cmd))
    | .halted b=>.inr (.inr b)
  invFun
    | .inl (q,v)=>.working q v
    | .inr (.inl ((q,v),cmd))=>.accepting q v cmd
    | .inr (.inr b)=>.halted b
  left_inv x:=by cases x <;> rfl
  right_inv x:=by
    rcases x with ⟨q,v⟩|x
    · rfl
    · rcases x with ⟨⟨q,v⟩,cmd⟩|b <;> rfl

def texHierarchyInternalizedControlWidthMaterial (u m k g : Nat):Nat:=
  u*m+((u*m)*((g*3)^k)+2)

/-- Explicit finite encoding using the already actual finite
physical controller and one finite ordinary virtual control. The
pending symbol is one finite parallel command, so the compiled
ordinary machine has fixed state count before the input and horizon. -/
def texHierarchyInternalizedControlFinEquivMaterial {Q : Type} {u : Nat}
    (physical : Q≃Fin u) (m k g : Nat):
    TexHierarchyInternalizedControlMaterial Q (Fin m) k g≃
      Fin (texHierarchyInternalizedControlWidthMaterial u m k g):=
  let pair : (Q×Fin m)≃Fin (u*m):=(Equiv.prodCongr physical (Equiv.refl (Fin m))).trans finProdFinEquiv
  let accepting : ((Q×Fin m)×OriginalPaperParallelAction k (Fin g))≃Fin ((u*m)*((g*3)^k)):=
    (Equiv.prodCongr pair (texActualFixedParallelActionFinEquivMaterial k g)).trans finProdFinEquiv
  let carrier :=(Equiv.sumCongr pair ((Equiv.sumCongr accepting texActualFiniteRootBitEquivMaterial).trans finSumFinEquiv)).trans finSumFinEquiv
  (texHierarchyInternalizedControlCarrierEquivMaterial Q (Fin m) k g).trans carrier

/-- Specialize this finite encoding to the actual selected epoch
split physical controller. No additional work tape, source stream,
clock, or nonfinite state is part of its control. -/
def texHierarchySelectedInternalizedControlFinEquivMaterial (q b m k g : Nat):
    TexHierarchyInternalizedControlMaterial (TexUnitSplitControl q (10*b^5+1) 1 k g) (Fin m) k g≃
      Fin (texHierarchyInternalizedControlWidthMaterial (texActualFixedSplitControlWidthMaterial q (10*b^5+1) 1 k g) m k g):=
  texHierarchyInternalizedControlFinEquivMaterial (texActualFixedSplitControlFinEquivMaterial q (10*b^5+1) 1 k g) m k g

end TwoTapes.Physical.Preparation
