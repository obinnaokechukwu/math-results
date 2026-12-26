module
public import SharpSparseBases.AlgorithmMachineWeightedGroupProjection
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroup
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open SharpSparseBases.Algorithm WeightedGreedy GridJobs GridChosenSource
noncomputable section
variable {d a R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def clockP (d a U w W M:ℕ):ℕ:=
  GridChosenProvision.clockP d a U w W+(d*GridMiddleMaskLoop.axisP W+1)+(2*W^2+3)+
    2+WeightedThresholdMaster.clockP W M+1

set_option maxHeartbeats 1000000 in
theorem encoded_source (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i)) (seed:GridDraw Z b)
    (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀m p,p∈incidence m↔p∈E m) (F:Finset (GridCell (Fin R) (Fin N) Z)) (T W:ℕ)
    (hR':R≤W) (hN':N≤W) (hC':C≤W) (hT:T≤W) (hT0:0<T)
    (hs:∀i,sizes rz (R:=R) (N:=N) i≤W)
    (hU:∀i,LocalGridLookup.rad d R N b i≤W)
    (hw:(Recount.recountWire (rawRequests rz incidence)).length≤W)
    (r mult:ℕ) (hmult:0<mult) (hmr:mult≤r) (hr:r≤W)
    (costMid:Fin d→ℚ) (costLast:ℚ) (acc:List (List Bool)):
    let order:=fun i=>List.ofFn (rz i).symm
    let g:=draw Lims rz F seed
    let S:=retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g
    let G:=trimGrid S (siteOrder b N) T
    let mid:=GreedyBox.middleMask order (fun i=>Finset.univ.image (g i))
    let masks:=(WeightedAttemptCycle.allChecked E G hN r mult costMid costLast).map
      (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)
    ∃ n≤clockP d a Lims.U Lims.w W mid.length,∃ s:Bank d a→List Bool,
      Ticks (TM2.step (machine d a Lims.ha)) n
        (input (rawGrid Lims rz F incidence T) C r mult (TrialList.queueWire acc)) ⟨none,none,s⟩ ∧
      s (.threshold .out)=TrialList.queueWire (if (goodRows S T).Nonempty then masks.reverse++acc else acc):=by
  intro order g S G mid masks
  obtain ⟨p,hp,s,hproj,hRank,hSize,hI,hY,hM⟩:=projected Lims rz seed hR hN hC hb E incidence hinc F T W hR' hN' hC' hT hs hU hw
  let q0:=TrialList.queueWire acc
  let ts:=threshRaw C r mult q0
  let midRanks:=fun i=>UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(rz i (g i j)).val)
  let midSizes:=GridMiddleMaskLoop.sizes z
  let state:=midState (owners s ts) mid
  let I:=DenseRowRead.dense (GridRowColumns G)
  let M:=DenseRowRead.markedDense (GridRowColumns G) (gridMarks E G)
  let Y:=CellMarkPenalty.table (gridMarks E G)
  have hsize:∀i:Fin d,z i≤W:=by
    intro i
    have hi:=hs (GridChosenProvision.middleIndex i)
    rwa [GridChosenProvision.size_rad,rad_middle] at hi
  have hcount:∀i:Fin d,b i≤W:=by
    intro i;have hi:=hU (GridChosenProvision.middleIndex i);rwa [rad_middle] at hi
  obtain ⟨q,hq,hMid⟩:=GridMiddleMaskLoop.encoded_source rz g [] W hsize hcount
  simp only [List.append_nil] at hMid
  have hGrid:=grid_run Lims.ha _ s C r mult q0 p hproj
  have hSizes:∀i,s (.inl (GridChosenProvision.radial (GridChosenProvision.middleIndex i)))=midSizes i:=by
    intro i;rw [hSize,rad_middle];rfl
  have hMiddle:=middle_run Lims.ha s ts midRanks midSizes hRank hSizes mid q hMid
  have hi:state tableI=I:=guard_word s ts mid I hI
  have hguard:=guard_run Lims.ha state I hi (guard_scratch s ts mid)
  have hbit:I.any id=decide (goodRows S T).Nonempty:=GridGoodRowsGuard.exact_guard S T hT0
  rw [hbit] at hguard
  have hIlen:I.length=R*N:=DescriptorDataBound.dense_length _
  have hScan:2*I.length+3≤2*W^2+3:=by rw [hIlen,pow_two];gcongr
  have hprefix:=ticks_join (ticks_join hGrid hMiddle) hguard
  by_cases hgood:(goodRows S T).Nonempty
  · rw [ite_eq_left hgood]
    rw [decide_eq_true hgood] at hprefix
    have hGo:=guard_true Lims.ha state
    have hRawR:s (.inl (GridChosenProvision.radial 0))=List.replicate R false:=by rw [hSize,GridPrep.rowRad]
    have hRawN:s (.inl (GridChosenProvision.radial (Fin.last (d+1))))=List.replicate N false:=by rw [hSize,GridPrep.lastRad]
    have hv:=threshold_ready s R C N r mult I M Y mid q0 hRawR hRawN hI hM hY
    obtain ⟨t,ht,z',hT',hz'⟩:=WeightedThresholdMaster.encoded_source_compact W E G hR hC hN r mult hmult hmr hR' hC' hN' hr order costMid costLast acc
    change t≤WeightedThresholdMaster.clockP W mid.length at ht
    obtain ⟨u,hTh,hout⟩:=threshold_run Lims.ha state _ _ t hv hT'
    refine ⟨p+q+(2*I.length+3)+2+(t+1),?_,u,?_,hout.trans hz'⟩
    · unfold clockP;omega
    · exact ticks_join (ticks_join hprefix hGo) hTh
  · rw [ite_eq_right hgood]
    rw [decide_eq_false hgood] at hprefix
    refine ⟨p+q+(2*I.length+3)+2,?_,state,?_,queue_unchanged s C r mult mid q0⟩
    · unfold clockP;omega
    · exact ticks_join hprefix (guard_false Lims.ha state)

end
end SharpSparseBases.Algorithm.Binary.WeightedGroup
