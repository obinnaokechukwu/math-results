module
public import WindowTexActualMovingRetiredPayloadCausalMaterial
public import WindowTexActualMovingStationaryOutsideCoveredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- On the actual failed or true-last ending, no additional slot is
retired. The same strict child's virtual run changes no earlier
emission coordinate and no uncovered stationary coordinate.
Exact raw measured A/B exterior transports the old physical record;
there is no second logical run or assumed after-chart. -/
theorem texActualMovingEndingHistoryFromMeasuredExteriorMaterial {A B k g:Nat}
    (datum:Fin A→Fin k→Fin g×Bool) (read:Fin B→Fin k→Fin g×Bool)
    (A1 D0 W:Int) (L K m n:Nat)
    (parent entry out:TexActualVirtualRecordMaterial k g)
    (origin:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor:Nat) (rows:List (Fin k→Fin g))
    (actual:texActualVirtualRun source m cursor entry=some (out,rows))
    (mp:0<m) (station:D0+Int.ofNat (4*L)<W)
    (beforeA afterA:Int→Fin A) (beforeB afterB:Int→Fin B)
    (retired:TexActualMovingRetiredPayloadMaterial datum A1 K m n origin reverse used entry beforeA)
    (outside:TexActualMovingStationaryOutsideCoveredMaterial read D0 L m n parent origin reverse used entry beforeB)
    (fit:∀ l,let center:=texActualMovingCenterAtMaterial origin reverse used n
      center l-Int.ofNat m≤entry.head l ∧ entry.head l≤center l+Int.ofNat m)
    (heldA:∀ i<n,∀ t<m,afterA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)=
      beforeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t))
    (heldB:∀ z,z<W → afterB z=beforeB z):
    TexActualMovingRetiredPayloadMaterial datum A1 K m n origin reverse used out afterA ∧
    TexActualMovingStationaryOutsideCoveredMaterial read D0 L m n parent origin reverse used out afterB := by
  constructor
  · intro i hi l t ht
    dsimp only
    rw [heldA i hi t ht]
    have prev:=retired i hi l t ht
    refine ⟨prev.1,?_⟩
    intro active
    exact (prev.2 active).trans (texActualMovingEarlierEmissionLocalityMaterial source m cursor n i t entry out rows actual
      origin reverse used l hi active mp (fit l)).symm
  · have next:=texActualMovingStationaryOutsideCoveredCarryMaterial read D0 L m n 0 parent entry out origin reverse used source cursor rows actual
      beforeB afterB outside fit (fun i hi l=>congrArg (fun w=>read w l)
        (heldB _ ((Int.add_le_add_left (Int.ofNat_le.mpr hi) D0).trans_lt station)))
    exact next

end TwoTapes.Physical.Preparation
