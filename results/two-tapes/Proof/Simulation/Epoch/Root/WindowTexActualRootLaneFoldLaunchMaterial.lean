module
public import WindowTexActualRootMeasuredLaneFoldMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal launch address of the fixed list controller.
The address depends only on its finite static list and tables,
not on physical data or on any reached time. -/
def texActualRootLaneFoldLaunchMaterial {k a b : Nat} (banks : Fin k→Table 13 a b) :
    (lanes : List (Fin k))→Fin (texActualRootLaneFoldBankMaterial banks lanes).count
  | []=>⟨0,by change 0<2; decide⟩
  | _::rest=>phaseSpliceOldMode 13 (texActualRootLaneFoldLaunchMaterial banks rest)

theorem texActualRootLaneFoldLaunchValMaterial {k a b : Nat} (banks : Fin k→Table 13 a b)
    (lanes : List (Fin k)) : (texActualRootLaneFoldLaunchMaterial banks lanes).val=0 :=by
  induction lanes with
  | nil => rfl
  | cons j rest ih =>
    change (texActualRootLaneFoldLaunchMaterial banks rest).val=0
    exact ih

theorem texActualRootLaneFoldLaunchViewMaterial {k a b n : Nat}
    (banks : Fin k→Table 13 a b) (lanes : List (Fin k)) (x : Configuration n a b) :
    (texActualRootLaneFoldBankMaterial banks lanes).enter (phaseSpliceView (0:Fin 2) x)=
      phaseSpliceView (texActualRootLaneFoldLaunchMaterial banks lanes) x :=by
  induction lanes with
  | nil => rfl
  | cons j rest ih =>
    change phaseSpliceOldCfg 13 ((texActualRootLaneFoldBankMaterial banks rest).enter (phaseSpliceView (0:Fin 2) x))=_
    exact congrArg (phaseSpliceOldCfg 13) ih

theorem texActualRootLaneFoldCountMaterial {k a b : Nat} (banks : Fin k→Table 13 a b)
    (lanes : List (Fin k)) : (texActualRootLaneFoldBankMaterial banks lanes).count=2+13*lanes.length :=by
  induction lanes with
  | nil => rfl
  | cons j rest ih =>
    change (texActualRootLaneFoldBankMaterial banks rest).count+13=2+13*(rest.length+1)
    rw [ih]
    omega

end TwoTapes.Physical.Preparation
