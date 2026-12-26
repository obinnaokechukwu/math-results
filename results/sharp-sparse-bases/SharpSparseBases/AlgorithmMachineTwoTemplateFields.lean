module
public import SharpSparseBases.AlgorithmMachineTwoTemplateWords

/-! Exact source frame sensitivity to the future-draw count. For each
of the two branches only three literal static words change: unary ell,
unary first cap, binary first query degree. The retained selected
prefix is a distinct owner already committed by PrefixSelect. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTemplateLower
set_option synthInstance.maxSize 10000
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoCandidateCycle TwoCandidateStatic TwoCountJobs
variable {N R r p:ℕ} {Z:Fin 0→Type}
def qEll:TwoTableJob.Bank:=.job (.inr (.core .ell))
def qCap:TwoTableJob.Bank:=.job (.inr (.writer (some 0)))
def qQuery:TwoTableJob.Bank:=.job (.inr (.writer (some 6)))

theorem static_field_update (b:Bool) (B V l l' k weight:ℕ):
    TwoTableLoopSource.staticFields (N:=N) b B V l k weight=
      Function.update (Function.update (TwoTableLoopSource.staticFields (N:=N) b B V l' k weight) 0
        (TwoTableLoopSource.staticFields (N:=N) b B V l k weight 0)) 6
        (TwoTableLoopSource.staticFields (N:=N) b B V l k weight 6):=by
  funext j
  fin_cases j <;> rfl

theorem static_field_equal (b:Bool) (B V l l' k weight:ℕ) (j:Fin 12) (h0:j≠0) (h6:j≠6):
    TwoTableLoopSource.staticFields (N:=N) b B V l k weight j=
      TwoTableLoopSource.staticFields (N:=N) b B V l' k weight j:=by
  rw [congrFun (static_field_update (N:=N) b B V l l' k weight) j,Function.update_of_ne h6,Function.update_of_ne h0]


end SharpSparseBases.Algorithm.Binary.TwoTemplateLower
