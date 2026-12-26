module
public import SharpSparseBases.AlgorithmMachineWeightedGroupReady
public import SharpSparseBases.AlgorithmMachineGridChosenProjectionTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroup
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open SharpSparseBases.Algorithm WeightedGreedy GridJobs GridChosenSource
noncomputable section
variable {d a R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def rawGrid (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (T:ℕ):GridChosenProvision.Bank d a→List Bool:=
  GridChosenProvision.owners
    (GridPrep.cfg none none (GridPrep.rawFrame b z R N Lims.w Lims.B Lims.RT
      (LocalDense.table (classPredicate rz F) (List.ofFn (sizes rz (R:=R) (N:=N)))))).stk
    C T (Recount.recountWire (rawRequests rz incidence))
def draw (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (seed:GridDraw Z b):GridDraw Z b:=
  gridChoose (fun k:GridSlot b=>List.ofFn (rz k.1).symm) (slotsOrder b) F fullGridSupport (fullGridSeed seed) a Lims.B Lims.RT

theorem rad_middle (z:Fin d→ℕ) (R N:ℕ) (i:Fin d):
    LocalGridLookup.rad d R N z (GridChosenProvision.middleIndex i)=z i:=by
  unfold LocalGridLookup.rad GridChosenProvision.middleIndex LocalGridMembership.dims
  change (List.ofFn z ++ [N])[i.val] = z i
  rw [List.getElem_append_left (by simp),List.getElem_ofFn]

set_option maxHeartbeats 1000000 in
theorem projected (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i)) (seed:GridDraw Z b)
    (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀m p,p∈incidence m↔p∈E m) (F:Finset (GridCell (Fin R) (Fin N) Z)) (T W:ℕ)
    (hR':R≤W) (hN':N≤W) (hC':C≤W) (hT:T≤W)
    (hs:∀i,sizes rz (R:=R) (N:=N) i≤W)
    (hU:∀i,LocalGridLookup.rad d R N b i≤W)
    (hw:(Recount.recountWire (rawRequests rz incidence)).length≤W):
    let g:=draw Lims rz F seed
    let G:=GridProjectedLoop.sourceGrid F g T
    let I:=DenseRowRead.dense (GridRowColumns G)
    let Y:=CellMarkPenalty.table (gridMarks E G)
    let M:=DenseRowRead.markedDense (GridRowColumns G) (gridMarks E G)
    ∃ n≤GridChosenProvision.clockP d a Lims.U Lims.w W,
      ∃ s, Ticks (TM2.step (GridChosenProvision.machine d a Lims.ha)) n
        ⟨some (.choose (GridPrep.startPhase d a)),none,rawGrid Lims rz F incidence T⟩ ⟨none,none,s⟩ ∧
      (∀ i,s (.inl (GridChosenProvision.rank i))=UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(rz i (g i j)).val)) ∧
      (∀ i,s (.inl (GridChosenProvision.radial i))=List.replicate (LocalGridLookup.rad d R N z i) false) ∧
      s (GridChosenProvision.iOwner d a)=I ∧ s (GridChosenProvision.yOwner d a)=Y ∧ s (GridChosenProvision.mOwner d a)=M:=by
  intro g G I Y M
  obtain ⟨n,hn,s,hp,hview⟩:=GridChosenProvision.encoded_chosen_projection_compact Lims rz seed hR hN hC hb E incidence hinc F T W
    hR' hN' hC' hT hs hU hw
  refine ⟨n,hn,s,hp,?_,?_,?_⟩
  · intro i
    have h:=GridChosenProvision.sourceRank_exact s _ _ _ _ _ _ _ _ _ _ _ _ hview i
    rw [h,GridChosenProvision.chosen_middle]
    rfl
  · intro i
    have h:=GridChosenProvision.sourceSize_exact s _ _ _ _ _ _ _ _ _ _ _ _ hview i
    rw [h,GridChosenProvision.size_rad]
  · exact GridChosenProvision.finalOwners_exact s _ _ hview

end
end SharpSparseBases.Algorithm.Binary.WeightedGroup
