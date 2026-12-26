module
public import WindowTexActualFirstSignRawMeasuredMaterial
public import WindowTexActualFirstSignPadTerminalMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Literal actual uniform fixed sign bank. The finite selected
logical lane is fixed at construction and negative is the
already selected sign branch, not a runtime tape oracle. -/
def texActualFirstSignUniformTableMaterial {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (negative : Bool)
    (lo hi : Fin a→Bool) (j : Fin k) :
    Table (19+k) a (TexEpochRecordGuideSize r*b) :=
  let raw:=texActualFirstSignRawTableMaterial D hg negative lo hi j.val
  texActualFirstSignPadTerminalTableMaterial (by omega : 0<6+(8+(j.val+2))+3)
    (by have _h:=j.isLt; omega) raw

end TwoTapes.Physical.Preparation
