module
public import WindowTexActualFiniteCommandExtensionMaterial
import Init.Data.List.OfFn

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Every actual source supplying its first T commands determines
a finite command word of precisely that length. The word is solely
a proof witness for the causal finite-prefix endpoint; the
physical simulator neither receives T nor reads this witness
instead of its own source. Its real consultation replay uses
only the genuine positions strictly below T. -/
theorem texActualGeneralSourceFinitePrefixMaterial {Cmd : Type}
    (source : CommandSchedule Cmd) (T : Nat)
    (available : ∀ i<T,∃ cmd,source i=some cmd):
    ∃ commands : List Cmd,commands.length=T ∧
      ∀ i<T,texActualFiniteCommandSourceMaterial commands i=source i:=by
  let commands:=List.ofFn (fun i:Fin T=>Classical.choose (available i.val i.isLt))
  refine ⟨commands,List.length_ofFn,?_⟩
  intro i hi
  unfold texActualFiniteCommandSourceMaterial
  change (List.ofFn (fun j:Fin T=>Classical.choose (available j.val j.isLt)))[i]?=source i
  rw [List.getElem?_ofFn,dite_eq_left hi]
  exact (Classical.choose_spec (available i hi)).symm

end TwoTapes.Physical.Preparation
