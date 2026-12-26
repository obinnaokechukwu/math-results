module
public import SharpSparseBases.AlgorithmMachineGridFinalProjectionClock
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridFinalProjection
open Turing ConditionalTM2 CountedStackCompiler LocalOdometer
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
def inputP (H W:ℕ):ℕ:=W*(W+2)+1+W^H+W+major H W*W+major H W+W^2+1
theorem axis_wire_bound (xs:List ℕ) (W:ℕ) (hl:xs.length≤W) (h:∀x∈xs,x≤W):
    (UnaryRecordLookup.wire xs).length≤W*(W+2)+1:=by
  unfold UnaryRecordLookup.wire
  have hh:=GridSiteClock.flat_length xs Recount.addrWire (W+2) (by intro x hx;simp [Recount.addrWire];have:=h x hx;omega)
  have hk:=Nat.mul_le_mul_right (W+2) hl
  rw [List.length_append]
  change _+1≤_
  omega
theorem site_input_bound {H:ℕ} (hH:0<H) (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (E:List Recount.Request) (P:List ℕ→Bool) (W:ℕ)
    (hs:∀i,sizes i≤W) (ha:∀i,(axes i).length≤W) (hf:∀i,∀x∈axes i,x≤W)
    (hE:(Recount.recountWire E).length≤W):
    Bounded (GridSiteLoop.owners hH (initialState (GridSiteLoop.radices axes)) sizes axes E P [] [] [] []) (inputP H W):=by
  intro k
  have hprod:(List.ofFn sizes).prod≤W^H:=by
    have h:=GridSiteClock.prod_bound (List.ofFn sizes) W (by intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact hs i)
    simpa using h
  cases k with
  | hi j=>
    have hh:=ha j.rev
    simp [GridSiteLoop.owners,initialState,GridSiteLoop.radices,inputP]
    omega
  | raw | marks=>simp [GridSiteLoop.owners]
  | core k=>cases k with
    | revMarks | revHit | clearWork=>simp [GridSiteLoop.owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners]
    | site k=>cases k with
      | select j=>cases j with
        | axis i=>
          have hh:=axis_wire_bound (axes i) W (ha i) (hf i)
          change (UnaryRecordLookup.wire (axes i)).length≤ inputP H W
          unfold inputP;omega
        | index i=>
          simp [GridSiteLoop.owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners,GridSiteEval.input,GridSiteEval.owners,GridRankSelection.owners,GridSiteLoop.index,initialState,RowLookup.tokens]
        | rank i | used | saved=>simp [GridSiteLoop.owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners,GridSiteEval.input,GridSiteEval.owners,GridRankSelection.owners]
      | marks j=>cases j with
        | addr j=>cases j with
          | size i=>
            have hh:=hs i
            simp [GridSiteLoop.owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners,GridSiteEval.input,GridSiteEval.owners,CellAddressRecount.input,CellAddressRecount.owners,CellAddressWriter.owners,CellAddressWriter.tokens,RowLookup.tokens,inputP]
            omega
          | rank i | base | rev | out | work=>simp [GridSiteLoop.owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners,GridSiteEval.input,GridSiteEval.owners,CellAddressRecount.input,CellAddressRecount.owners,CellAddressWriter.owners]
        | read j=>cases j with
          | incidence=>change (Recount.recountWire E).length≤ inputP H W;unfold inputP;omega
          | zero | scratch=>simp [GridSiteLoop.owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners,GridSiteEval.input,GridSiteEval.owners,CellAddressRecount.input,CellAddressRecount.owners,CellMaskRecount.owners]
          | mask j=>cases j <;> simp [GridSiteLoop.owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners,GridSiteEval.input,GridSiteEval.owners,CellAddressRecount.input,CellAddressRecount.owners,CellMaskRecount.owners,CellMaskSet.owners]
          | read j=>cases j with
            | read j=>cases j <;> simp [GridSiteLoop.owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners,GridSiteEval.input,GridSiteEval.owners,CellAddressRecount.input,CellAddressRecount.owners,CellMaskRecount.owners,Recount.owners,RowLookup.owners]
            | stream | marksRev | marks=>simp [GridSiteLoop.owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners,GridSiteEval.input,GridSiteEval.owners,CellAddressRecount.input,CellAddressRecount.owners,CellMaskRecount.owners,Recount.owners]
      | hit j=>cases j with
        | data=>
          change (LocalDense.table P (List.ofFn sizes)).length≤ inputP H W
          simp [LocalDense.table,LocalDense.keys_length,inputP]
          omega
        | addr j=>cases j with
          | acc b=>cases b <;> simp [GridSiteLoop.owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners,GridSiteEval.input,GridSiteEval.owners,LocalAddressLookup.owners,LocalAddressChain.owners,LocalAddressChain.tokens,LocalUnaryAddress.tokens]
          | radix i | digit i | scratch=>simp [GridSiteLoop.owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners,GridSiteEval.input,GridSiteEval.owners,LocalAddressLookup.owners,LocalAddressChain.owners]
        | width | work | reversed | out=>simp [GridSiteLoop.owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners,GridSiteEval.input,GridSiteEval.owners,LocalAddressLookup.owners]
theorem initial_bound {H:ℕ} (hH:0<H) (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (E:List Recount.Request) (P:List ℕ→Bool)
    (R N C T L W:ℕ) (hR:R≤W) (hN:N≤W) (hC:C≤W) (hT:T≤W) (hL:L≤major H W)
    (hs:∀i,sizes i≤W) (ha:∀i,(axes i).length≤W) (hf:∀i,∀x∈axes i,x≤W)
    (hE:(Recount.recountWire E).length≤W):
    let rad:=GridGlobalTranspose.rad R N C
    Bounded (owners (GridSiteProjectionJoin.owners
      (GridSiteLoop.owners hH (initialState (GridSiteLoop.radices axes)) sizes axes E P [] [] [] [])
      (GridProjectedLoop.owners (GridProjectedStage.owners N C T L (L*C) [] [] [] []) [] []))
      (GridGlobalTranspose.owners (initialState (GridGlobalTranspose.odRad rad)) rad [] [] [] [])) (inputP H W):=by
  intro rad k
  have hsite:=site_input_bound hH sizes axes E P W hs ha hf hE
  have hLC:L*C≤major H W*W:=Nat.mul_le_mul hL hC
  have hNC:N*C≤W^2:=by simpa [pow_two] using Nat.mul_le_mul hN hC
  have hrad:∀i,rad i≤W:=by intro i;fin_cases i <;> simp [rad,GridGlobalTranspose.rad,hR,hN,hC]
  cases k with
  | grid j=>cases j with
    | site k=>exact hsite k
    | projection j=>cases j with
      | outI | outM=>simp [owners,GridSiteProjectionJoin.owners,GridProjectedLoop.owners]
      | stage j=>cases j with
        | chunk side j=>cases side <;> cases j <;> simp [owners,GridSiteProjectionJoin.owners,GridProjectedLoop.owners,GridProjectedStage.owners,GridRowChunk.tokens,inputP] <;> omega
        | project j | work | revI | revM=>simp [owners,GridSiteProjectionJoin.owners,GridProjectedLoop.owners,GridProjectedStage.owners]
        | template j=>fin_cases j <;> simp [owners,GridSiteProjectionJoin.owners,GridProjectedLoop.owners,GridProjectedStage.owners,GridProjectedStage.templates,GridRetainMask.tokens,GridTrimMask.tokens,GridMaskMarks.tokens,GridFoldOr.tokens,inputP] <;> omega
  | perm j=>cases j with
    | read j=>cases j with
      | addr j=>cases j with
        | radix i=>
          have hh:=hrad i
          simp [owners,GridGlobalTranspose.owners,LocalAddressLookup.owners,LocalAddressChain.owners,LocalAddressChain.tokens,LocalUnaryAddress.tokens,inputP]
          omega
        | digit i=>simp [owners,GridGlobalTranspose.owners,LocalAddressLookup.owners,LocalAddressChain.owners,LocalAddressChain.tokens,LocalUnaryAddress.tokens,GridGlobalTranspose.digits,initialState]
        | acc b=>cases b <;> simp [owners,GridGlobalTranspose.owners,LocalAddressLookup.owners,LocalAddressChain.owners,LocalAddressChain.tokens,LocalUnaryAddress.tokens]
        | scratch=>simp [owners,GridGlobalTranspose.owners,LocalAddressLookup.owners,LocalAddressChain.owners]
      | data | width | work | reversed | out=>simp [owners,GridGlobalTranspose.owners,LocalAddressLookup.owners]
    | hi j=>
      have h:=hrad (GridGlobalTranspose.slotAxis j)
      simp [owners,GridGlobalTranspose.owners,initialState,GridGlobalTranspose.odRad,inputP]
      omega
    | rev | out=>simp [owners,GridGlobalTranspose.owners]
end SharpSparseBases.Algorithm.Binary.GridFinalProjection
