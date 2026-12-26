module
public import WindowTexActualMovingReinstallHeaderBranchMaterial
public import WindowTexActualMovingReturnedWholePutMaterial
public import WindowTexActualEitherTerminalSpliceMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal original five-mode moving return header/readback bank.
Both actual physical header terminals launch the same actual record
reader. The previously absent old raw reader is replaced only by
the concrete field-verified actual whole returned-record rows. -/
def texActualMovingReadbackAfterHeaderTableMaterial {p a b k r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) :
    Table 5 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let head:=texActualMovingReinstallHeaderBranchTableMaterial (a:=TexActualSuccessShiftA p a) hd hr D hg
  let copy:=texActualMovingReturnedReadbackTableMaterial (a:=a) hp hd hh hr hg D
  texActualEitherTerminalSpliceMaterial head copy (1:Fin 3) (2:Fin 3) (0:Fin 2)

end TwoTapes.Physical.Preparation
