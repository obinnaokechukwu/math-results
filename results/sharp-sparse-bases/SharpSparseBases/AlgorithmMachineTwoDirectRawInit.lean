module
public import SharpSparseBases.AlgorithmMachineTwoDirectRawSource
public import SharpSparseBases.AlgorithmMachineTwoDirectRawDataEmpty

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRawProgram
open TwoDirectRawLayout
open TwoDirectPreparedOuter (H D)
open TwoDirectRoundRefresh (keep template)
open TwoDirectRawDataAlias (dataRoute route_none route_keep rawWords hostWords data_exact persistent_empty raw_dimensions)
open TwoSampleRowSource TwoDirectFeedback
noncomputable section
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 5000000
local instance hEq3:DecidableEq H:=TwoDirectRoundHost.bankEq
local instance hFinite3:Fintype H:=TwoDirectOuter.hFinite
theorem queue_not_slot (i:Fin 11):queueHost≠TwoDirectScratchSeed.slots i:=by fin_cases i <;> intro h <;> cases h
variable {N C:ℕ}
theorem fillCorrect_of_scratch (T:TwoTable N C N) (x:Fin N)
    (hSame:∀ j,keep j=false→hostWords T x j=template T x (TwoPivotWidthSource.width N C) j)
    (hrest:∀ j,keep j=false→j≠queueHost→(∀i,j≠TwoDirectScratchSeed.slots i)→
      template T x (TwoPivotWidthSource.width N C) j=[]):
    fillCorrect T x:=by
  intro j
  let s:=rawWords T x
  let w:=TwoPivotWidthSource.width N C
  have hxw:=raw_dimensions T x
  by_cases hq:j=queueHost
  · subst j
    rw [TwoDirectScratchSeed.filled_other _ _ _ _ queue_not_slot]
    simp [preHost,queue_none]
  · rw [ite_eq_right hq]
    by_cases hj:∃ i,TwoDirectScratchSeed.slots i=j
    · obtain ⟨i,rfl⟩:=hj
      rw [TwoDirectScratchSeed.filled_at]
      have he:=TwoDirectScratchSeed.seed_values T x w i
      have h1:s xKey=List.replicate x.val false:=hxw.2.2.1
      have h2:s wKey=List.replicate w false:=hxw.2.2.2.2
      change TwoDirectScratchSeed.ready (s xKey) (s wKey) (TwoDirectScratchSeed.route i)=_
      rw [h1,h2,hSame _ (TwoDirectScratchSeed.seed_keep i)]
      exact he.symm
    · rw [TwoDirectScratchSeed.filled_other _ _ _ _ (fun i h=>hj ⟨i,h.symm⟩)]
      cases h:dataRoute j with
      | some k=>exact (show preHost dataRoute s j=s k by simp [preHost,h]).trans (data_exact T x h)
      | none=>
        have he:preHost dataRoute s j=[]:=by simp [preHost,h]
        rw [he]
        cases hk:keep j
        · rw [hSame j hk,hrest j hk hq (fun i h=>hj ⟨i,h.symm⟩)]
        · exact (persistent_empty T x j hk h).symm
end
end SharpSparseBases.Algorithm.Binary.TwoDirectRawProgram
