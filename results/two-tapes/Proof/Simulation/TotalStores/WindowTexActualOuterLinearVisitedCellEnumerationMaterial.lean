module
public import WindowTexActualEpochFixedUnitBankMaterial
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Literal finite enumeration of the two tape/address rectangles
from the actual visited-head fence. The tape tag is included, so
equal addresses on different tapes are two distinct cells. -/
def texActualOuterVisitIntervalCellMaterial (origin : Fin 2→Int) (radius : Nat)
    (j : Fin (2*(2*radius+1))) : Cell 2 :=
  let pair:= (finProdFinEquiv : (Fin 2×Fin (2*radius+1))≃Fin (2*(2*radius+1))).symm j
  (pair.1,origin pair.1-Int.ofNat radius+Int.ofNat pair.2.val)

theorem texActualOuterVisitIntervalCellCoverMaterial (origin : Fin 2→Int) (radius : Nat)
    (i : Fin 2) (z : Int)
    (left : origin i-Int.ofNat radius≤z) (right : z≤origin i+Int.ofNat radius) :
    ∃ j : Fin (2*(2*radius+1)),texActualOuterVisitIntervalCellMaterial origin radius j=(i,z) :=by
  let d:=(z-(origin i-Int.ofNat radius)).toNat
  have nonnegative : 0≤z-(origin i-Int.ofNat radius):=by omega
  have cast : Int.ofNat d=z-(origin i-Int.ofNat radius):=Int.toNat_of_nonneg nonnegative
  have bound : d<2*radius+1:=by
    change origin i-(radius:Int)≤z at left
    change z≤origin i+(radius:Int) at right
    change (d:Int)=z-(origin i-(radius:Int)) at cast
    omega
  let pair : Fin 2×Fin (2*radius+1):=(i,⟨d,bound⟩)
  let e : (Fin 2×Fin (2*radius+1))≃Fin (2*(2*radius+1)):=finProdFinEquiv
  refine ⟨e pair,?_⟩
  unfold texActualOuterVisitIntervalCellMaterial
  change (let p:=e.symm (e pair); (p.1,origin p.1-Int.ofNat radius+Int.ofNat p.2.val))=(i,z)
  rw [e.symm_apply_apply]
  change (i,origin i-Int.ofNat radius+Int.ofNat d)=(i,z)
  have back : origin i-Int.ofNat radius+Int.ofNat d=z:=by rw [cast];omega
  rw [back]

/-- The actual short-prefix all-visit fence of radius
2*arena*(T+1), through the final report, is covered by at most
(16*arena+2)*T distinct tape/address slots for every positive T.
This counts the whole rectangle, including possible unvisited
positions, not just report-row samples. -/
theorem texActualOuterLinearVisitedCellEnumerationMaterial (arena T : Nat)
    (positive : 0<T) (origin : Fin 2→Int) :
    ∃ n : Nat,n≤(16*arena+2)*T∧∃ locate : Fin n→Cell 2,
      ∀ i z,origin i-Int.ofNat ((2*arena)*(T+1))≤z →
        z≤origin i+Int.ofNat ((2*arena)*(T+1)) → ∃ j,locate j=(i,z) :=by
  let R:=(2*arena)*(T+1)
  have cap : R≤(4*arena)*T:=calc
    _≤(2*arena)*(2*T):=Nat.mul_le_mul_left _ (by omega)
    _=_:=by ring
  have count : 2*(2*R+1)≤(16*arena+2)*T:=calc
    _≤2*(2*((4*arena)*T)+1):=by omega
    _=16*arena*T+2:=by ring
    _≤16*arena*T+2*T:=by omega
    _=_:=by ring
  exact ⟨2*(2*R+1),count,texActualOuterVisitIntervalCellMaterial origin R,
    fun i z left right=>texActualOuterVisitIntervalCellCoverMaterial origin R i z left right⟩

end TwoTapes.Physical.Preparation
