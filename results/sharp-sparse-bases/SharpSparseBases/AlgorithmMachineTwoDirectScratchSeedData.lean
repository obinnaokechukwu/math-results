module
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundHostTape
public import SharpSparseBases.AlgorithmMachineFiniteFanout
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundRefreshData
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectScratchSeed
open TwoDirectRoundHost
def dirKey (j:TwoAllDirectSource.Bank):Bank:=
  .inr (.inl (.inr (.inl (.inl (.inl (.inr (.inl j)))))))
def seedWidth (i:Fin TwoWidthCircuit.S):Bank:=
  dirKey (.inr (.inl (TwoAllTrials.childSlot (.inl (.source i)))))
def seedEnum (f:TwoThresholdTriples.Field):Bank:=dirKey (.inl (.value f))
def seedStream:Bank:=dirKey (.inr (.inl TwoAllTrials.streamOwner))
def seedTail:Bank:=.inr (.inl (.inr (TwoResidualCandidates.lib .tail)))
def seedX:Bank:=.inr (.inl (.inr (.inl (.inl (.inr (.inl .x))))))
def seedSingle:Bank:=.inr (.inl (.inr (.inl (.inl (.inr TwoDirectSampleFixed.singletonOwner)))))
def seedW:Bank:=.inr (.inl (.inr (.inl (.inr .width))))
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
local instance bankEq:DecidableEq TwoDirectRoundHost.Bank:=TwoDirectRoundHost.bankEq
def slots:Fin 11→TwoDirectRoundHost.Bank:=
  ![seedX,seedW,seedWidth 1,seedWidth 2,seedWidth 3,seedEnum .l,seedEnum .k,seedEnum .t,
    seedStream,seedTail,seedSingle]
-- Separate queue sentinel supplied by feedback/static input stage.
theorem slots_inj:Function.Injective slots:=by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction
def route:Fin 11→Fin 7:=![0,1,2,3,4,5,6,5,2,2,2]

open TwoSampleRowSource TwoDirectFeedback TwoDirectRoundRefresh
variable {N r:ℕ}
theorem seed_keep (i:Fin 11):keep (slots i)=false:=by fin_cases i <;> rfl
theorem seed_values (T:TwoTable N r N) (x:Fin N) (w:ℕ) (i:Fin 11):
    template T x w (slots i)=
      (![List.replicate x.val false,List.replicate w false,[false],[false,false],[false,false,false],[true],[true,true]]:Fin 7→List Bool) (route i):=by
  fin_cases i <;> rfl
end SharpSparseBases.Algorithm.Binary.TwoDirectScratchSeed
