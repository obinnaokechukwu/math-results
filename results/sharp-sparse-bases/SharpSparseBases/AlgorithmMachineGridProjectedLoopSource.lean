module
public import SharpSparseBases.AlgorithmMachineGridProjectedLoop
public import SharpSparseBases.AlgorithmMachineGridGlobalProjectionMeaning
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridProjectedLoop
open Turing ConditionalTM2 SharpSparseBases.Algorithm WeightedGreedy GridProjectedRow GridProjectionMeaning GridChosenSource
variable {d R N C:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ} [∀i,DecidableEq (Z i)]
def sourceGrid (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (T:ℕ):RetainedGrid F g:=
  trimGrid (retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g) (siteOrder b N) T
def sourceRow (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (x:Fin R) (T:ℕ) (hb:∀i,0<b i):Row N C T:=by
  let G:=sourceGrid F g T
  have hn:enumIndex b≠[]:=by
    let p:GridIndex b:=fun i=>⟨0,hb i⟩
    intro he
    have h:=enumIndex_complete b p
    rw [he] at h
    simp at h
  refine ⟨GridRowTrimJoin.rawRows F g x,sourceBlocks E G x,?_,?_,?_,?_,?_,?_⟩
  · intro r hr;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hr;simp
  · simpa [GridRowTrimJoin.rawRows] using hn
  · intro r hr;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hr;simp
  · simpa [sourceBlocks] using hn
  · intro xs hx z hz
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hx
    obtain ⟨y,rfl⟩:=List.mem_ofFn.mp hz
    simp
  · rw [source_i];exact (trimmed_exact F g x T).symm
def sourceRows (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (T:ℕ) (hb:∀i,0<b i):List (Row N C T):=
  List.ofFn (fun x=>sourceRow F g E x T hb)
theorem sourceRaw_width (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (x:Fin R) (T:ℕ) (hb:∀i,0<b i):
    (sourceRow F g E x T hb).rawWire.length=(siteOrder b N).length:=by
  simp [Row.rawWire,sourceRow,GridRowTrimJoin.rawRows,siteOrder,List.length_flatten,List.length_flatMap,List.map_map,Function.comp_def]
theorem sourceMark_width (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (x:Fin R) (T:ℕ) (hb:∀i,0<b i):
    (sourceRow F g E x T hb).markWire.length=(siteOrder b N).length*C:=by
  change (rawMarkWire (sourceBlocks E (sourceGrid F g T) x)).length=_
  rw [source_raw_marks]
  simp [rawOriginalMarks,List.length_flatMap]
theorem sourceRaw (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (T:ℕ) (hb:∀i,0<b i):
    rawAll (sourceRows F g E T hb)=(sourceSites R N b).map (fun p=>decide (actualCell g p∈F)):=by
  rw [source_hits_rows]
  simp [rawAll,sourceRows,Row.rawWire,sourceRow,List.flatMap_def,List.map_ofFn,Function.comp_def]
theorem sourceMarks (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (T:ℕ) (hb:∀i,0<b i):
    markAll (sourceRows F g E T hb)=(sourceSites R N b).flatMap (fun p=>List.ofFn (fun m=>decide (actualCell g p∈E m))):=by
  rw [source_marks_rows]
  simp only [markAll,sourceRows,Row.markWire,sourceRow,List.flatMap_def,List.map_ofFn,Function.comp_def]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext x
  exact source_raw_marks E _ x
theorem sourceI (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (T:ℕ) (hb:∀i,0<b i):
    iAll (sourceRows F g E T hb)=DenseRowRead.dense (GridRowColumns (sourceGrid F g T)):=by
  rw [←global_i_table (sourceGrid F g T)]
  simp only [iAll,sourceRows,List.flatMap_def,List.map_ofFn,Function.comp_def]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext x
  change GridFoldOr.finalSeen _ (iBlocks (sourceBlocks E (sourceGrid F g T) x))=_
  rw [source_i,selected_fold]
theorem sourceM (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (T:ℕ) (hb:∀i,0<b i):
    mAll (sourceRows F g E T hb)=DenseRowRead.dense (fun z:Fin (R*N)=>let p:Fin R×Fin N:=finProdFinEquiv.symm z; retainedRowMarks E (sourceGrid F g T) p.1 p.2):=by
  rw [←global_mark_table E (sourceGrid F g T)]
  simp only [mAll,sourceRows,List.flatMap_def,List.map_ofFn,Function.comp_def]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext x
  change GridFoldOr.finalSeen _ (mBlocks (sourceBlocks E (sourceGrid F g T) x))=_
  rw [source_m,marked_fold]
theorem encoded_source (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (T:ℕ) (hN:0<N) (hC:0<C) (hb:∀i,0<b i):
    let rows:=sourceRows F g E T hb
    let L:=(siteOrder b N).length
    let M:=L*C
    let G:=sourceGrid F g T
    let raw:=(sourceSites R N b).map (fun p=>decide (actualCell g p∈F))
    let marks:=(sourceSites R N b).flatMap (fun p=>List.ofFn (fun m=>decide (actualCell g p∈E m)))
    let I:=DenseRowRead.dense (GridRowColumns G)
    let D:=DenseRowRead.dense (fun z:Fin (R*N)=>let p:Fin R×Fin N:=finProdFinEquiv.symm z; retainedRowMarks E G p.1 p.2)
    ∃ n≤loopPrice rows+I.length+D.length+3,Ticks (TM2.step machine) n
      (cfg (some .check) none (GridProjectedStage.owners N C T L M raw marks [] []) [] [])
      (cfg none none (GridProjectedStage.owners N C T L M [] [] [] []) I D):=by
  intro rows L M G raw marks I D
  have hL:∀r∈rows,r.rawWire.length=L:=by
    intro r hr;obtain ⟨x,rfl⟩:=List.mem_ofFn.mp hr
    exact sourceRaw_width F g E x T hb
  have hM:∀r∈rows,r.markWire.length=M:=by
    intro r hr;obtain ⟨x,rfl⟩:=List.mem_ofFn.mp hr
    exact sourceMark_width F g E x T hb
  obtain ⟨n,hn,h⟩:=encoded hN hC rows L M hL hM
  rw [sourceRaw,sourceMarks,sourceI,sourceM] at h
  rw [sourceI,sourceM] at hn
  exact ⟨n,hn,h⟩
end SharpSparseBases.Algorithm.Binary.GridProjectedLoop
