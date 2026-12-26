module
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionLiteral
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
open Turing CountedStackCompiler GridChosenSource
noncomputable section
variable {d a R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)]
theorem rawChild_queue_frame (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (T r mult:ℕ) (out:List Bool) (j:WeightedGroup.Bank d a) (hj:j≠queue):
    rawChild Lims rz F incidence T r mult out j=rawChild Lims rz F incidence T r mult [] j:=by
  cases j with
  | grid _=>rfl
  | middle _=>rfl
  | guardSaved=>rfl
  | threshold j=>cases j with
    | out=>exact (hj rfl).elim
    | _=>rfl

theorem source_length_bound_noqueue (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (T r mult W:ℕ)
    (hC:C≤W) (hT:T≤W) (hr:r≤W) (hm:mult≤W) (hw:(Recount.recountWire (rawRequests rz incidence)).length≤W):
    ∀j,(rawSource Lims rz F incidence T r mult j).length≤WeightedGroup.inputP d Lims.U Lims.w W 0:=
  source_length_bound Lims rz F incidence T r mult W [] hC hT hr hm hw

theorem raw_input_except (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (T r mult W:ℕ) (out:List Bool)
    (hC:C≤W) (hT:T≤W) (hr:r≤W) (hm:mult≤W) (hw:(Recount.recountWire (rawRequests rz incidence)).length≤W):
    ∀j:WeightedGroup.Bank d a,j≠queue→(rawChild Lims rz F incidence T r mult out j).length≤WeightedGroup.inputP d Lims.U Lims.w W 0:=by
  intro j hj
  rw [rawChild_queue_frame Lims rz F incidence T r mult out j hj]
  exact WeightedGroup.raw_input_bound Lims rz F incidence T W r mult [] hC hT hr hm hw j
end
end SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
