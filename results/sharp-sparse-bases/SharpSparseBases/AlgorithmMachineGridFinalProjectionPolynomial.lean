module
public import SharpSparseBases.AlgorithmMachineGridFinalProjectionEndpoint
public import SharpSparseBases.AlgorithmMachineGridFinalProjectionInputBound
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridFinalProjection
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler LocalOdometer
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_source_polynomial_one_tape (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b)
    (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀m p,p∈incidence m↔p∈E m) (F:Finset (GridCell (Fin R) (Fin N) Z)) (T W:ℕ)
    (hR':R≤W) (hN':N≤W) (hC':C≤W) (hT:T≤W)
    (hs:∀j,sizes rz (R:=R) (N:=N) j≤W) (ha:∀j,(chosen rz g (R:=R) (N:=N) j).length≤W)
    (hw:(Recount.recountWire (rawRequests rz incidence)).length≤W):
    let hH:0<d+2:=by omega
    let axes:=chosen rz g (R:=R) (N:=N)
    let ss:=sizes rz (R:=R) (N:=N)
    let es:=rawRequests rz incidence
    let P:=classPredicate rz F
    let cap:=(sourceSites R N b).length
    let raw:=(sourceSites R N b).map (fun p=>decide (actualCell g p∈F))
    let marks:=(sourceSites R N b).flatMap (fun p=>List.ofFn (fun m=>decide (actualCell g p∈E m)))
    let L:=(siteOrder b N).length
    let M:=L*C
    let G:=GridProjectedLoop.sourceGrid F g T
    let I:=DenseRowRead.dense (GridRowColumns G)
    let D:=DenseRowRead.dense (fun z:Fin (R*N)=>let p:Fin R×Fin N:=finProdFinEquiv.symm z; retainedRowMarks E G p.1 p.2)
    let D':=DenseRowRead.markedDense (GridRowColumns G) (retainedRowMarks E G)
    let rad:=GridGlobalTranspose.rad R N C
    let gridIn:=GridSiteProjectionJoin.owners
        (GridSiteLoop.owners hH (initialState (GridSiteLoop.radices axes)) ss axes es P [] [] [] [])
        (GridProjectedLoop.owners (GridProjectedStage.owners N C T L M [] [] [] []) [] [])
    let gridOut:=GridSiteProjectionJoin.result
        (GridSiteLoop.owners hH (iterate (initialState (GridSiteLoop.radices axes)) cap) ss axes es P [] [] raw marks)
        (GridProjectedLoop.owners (GridProjectedStage.owners N C T L M [] [] [] []) I D)
    let a:Cfg (d+2):=⟨some (.grid (.site (GridSiteLoop.start hH))),none,owners gridIn
        (GridGlobalTranspose.owners (initialState (GridGlobalTranspose.odRad rad)) rad [] [] [] [])⟩
    let b:Cfg (d+2):=⟨none,none,owners gridOut
        (GridGlobalTranspose.owners (iterate (initialState (GridGlobalTranspose.odRad rad)) (R*C*N)) rad D [] D' [])⟩
    ∃ z:TapeCfg Alphabet (Phase (d+2)) Reg,∃ t≤tapeClock (inputP (d+2) W) (clockP (d+2) W),TrCfg b z ∧
      Ticks (TM1.step (tr (machine hH))) t (packedTape (inputP (d+2) W) a) z:=by
  intro hH axes ss es P cap raw marks L M G I D D' rad gridIn gridOut a b
  have hcap0:=cap_bound rz g hR hN hb W ha
  have hcap:cap≤major (d+2) W:=hcap0.trans (Nat.pow_le_pow_left (by omega) _)
  have hlen:cap=R*L:=by
    simp [cap,L,sourceSites,List.length_flatMap,List.map_ofFn,Function.comp_def,List.ofFn_const,List.sum_replicate]
  have hL:L≤major (d+2) W:=by
    have hh:L≤R*L:=by simpa using Nat.mul_le_mul_right L (show 1≤R by omega)
    exact hh.trans (hlen ▸ hcap)
  have hf:∀i,∀x∈axes i,x≤W:=fun i x hx=>(chosen_fits rz g i x hx).le.trans (hs i)
  have hbound:Bounded a.stk (inputP (d+2) W):=
    initial_bound hH ss axes es P R N C T L W hR' hN' hC' hT hL hs ha hf hw
  exact encoded_source_one_tape rz g hR hN hC hb E incidence hinc F T W hR' hN' hC' hT hs ha hw (inputP (d+2) W) hbound
end SharpSparseBases.Algorithm.Binary.GridFinalProjection
