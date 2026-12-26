module
public import WindowTexActualRootMeasuredCloseFoldMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualRootCloseFoldCountMaterial {k a b : Nat} (banks : Fin k→Table 7 a b) (lanes : List (Fin k)) :
    (texActualRootCloseFoldBankMaterial banks lanes).count=2+7*lanes.length :=by
  induction lanes with
  | nil => rfl
  | cons j rest ih =>
    change (texActualRootCloseFoldBankMaterial banks rest).count+7=2+7*(j::rest).length
    rw [ih,List.length_cons,Nat.mul_succ]
    omega

def texActualRootCloseFoldEntryMaterial {k a b : Nat} (banks : Fin k→Table 7 a b) (lanes : List (Fin k)) :
    Fin (texActualRootCloseFoldBankMaterial banks lanes).count :=
  ⟨0,by rw [texActualRootCloseFoldCountMaterial]; omega⟩

theorem texActualRootCloseFoldEntryViewMaterial {k a b : Nat} (banks : Fin k→Table 7 a b)
    (lanes : List (Fin k)) (d : Configuration 2 a b) (entry : d.state=0) :
    (texActualRootCloseFoldBankMaterial banks lanes).enter d=
      phaseSpliceView (texActualRootCloseFoldEntryMaterial banks lanes) d :=by
  induction lanes with
  | nil =>
    cases d
    simp_all [texActualRootCloseFoldBankMaterial,texActualRootCloseFoldEntryMaterial,phaseSpliceView]
  | cons j rest ih =>
    change phaseSpliceOldCfg 7 ((texActualRootCloseFoldBankMaterial banks rest).enter d)=_
    rw [ih]
    rfl

end TwoTapes.Physical.Preparation
