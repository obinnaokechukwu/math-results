module
public import WindowTexActualTotalStoreOrdinaryCommonBlankRecodingMaterial
public import WindowTexActualTotalBinaryStoreOrdinaryMeasuredUpperMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

theorem texActualTotalStoreCommonBlankMeasuredUpperMaterial {k:Nat}{Q Sym:Type}
    (cold:Fin 2→Sym)(M:Machine 2 Q (StoreTuple k) Sym (Fin k→Bool))
    (start:ReplayState 2 Q Sym)(C:ℝ)
    (upper:TexActualTotalStoreOrdinaryMeasuredUpperMaterial M start C):
    TexActualTotalStoreOrdinaryMeasuredUpperMaterial (texActualTotalStoreBlankMachineMaterial cold M)
      (texActualTotalStoreBlankStateMaterial cold start) C := by
  refine ⟨?_,?_⟩
  · intro q cmd xs
    exact upper.1 q cmd _
  · intro commands coins n nPos
    obtain ⟨paid,finish,rows,path,ordinal,answers,proper,bound⟩:=upper.2 commands coins n nPos
    have actual:=texActualTotalStoreBlankDecodeMaterial cold M (fun i=>some (commands i)) coins paid start
    rw [path] at actual
    refine ⟨paid,texActualTotalStoreBlankStateMaterial cold finish,rows,actual,ordinal,answers,?_,bound⟩
    intro t ht here trace prefixRun
    have same:=texActualTotalStoreBlankDecodeMaterial cold M (fun i=>some (commands i)) coins t start
    cases old:decode M (fun i=>some (commands i)) coins t start with
    | none=>rw [old] at same; rw [same] at prefixRun; contradiction
    | some pair=>
      obtain ⟨mid,oldTrace⟩:=pair
      have exactNew:decode (texActualTotalStoreBlankMachineMaterial cold M) (fun i=>some (commands i)) coins t
          (texActualTotalStoreBlankStateMaterial cold start)=
          some (texActualTotalStoreBlankStateMaterial cold mid,oldTrace):=by simpa only [old,Option.map_some] using same
      have stateEq:here=texActualTotalStoreBlankStateMaterial cold mid:=
        (Prod.mk.inj (Option.some.inj (prefixRun.symm.trans exactNew))).1
      rw [stateEq]
      exact proper t ht mid oldTrace old

end TwoTapes.Physical.Preparation
