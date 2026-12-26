module
public import SharpSparseBases.AlgorithmMachineSampleDecodeRearm
public import SharpSparseBases.AlgorithmMachineSampleGroupAttemptLayout
import Mathlib.Tactic
/-! Physical outer/group boundary: the actual parsed level and counts,
live bitmap and paid residual count are aliases of existing owners.
All other keys lie in the private group frame. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleOuterLoop
open Turing StackLinker CountedStackCompiler ConditionalTM2
abbrev GBank (d:ℕ):=SampleGroupAttempt.Bank d
def groupSlot {d:ℕ}:GBank d→Bank d (GBank d)
 | .source .level=>.decode .level
 | .source (.count i)=>.decode (.header (.field i.succ))
 | .source .residualCount=>.params .unary
 | .source .residual=>.params .res
 | k=>.group k
def groupBack {d:ℕ}:Bank d (GBank d)→GBank d
 | .decode .level=>.source .level
 | .decode (.header (.field i))=>Fin.cases .queue (fun j=>.source (.count j)) i
 | .params .unary=>.source .residualCount
 | .params .res=>.source .residual
 | .group k=>k
 | _=>.queue
theorem group_left {d:ℕ}:Function.LeftInverse (groupBack (d:=d)) groupSlot:=by
 intro k;cases k with | source k=>cases k <;> rfl | _=>rfl
def groupLayout (d:ℕ):Layout (SampleGroupAttempt.Alphabet (d:=d)) (Alphabet d (GBank d)):=
 ⟨⟨groupSlot,group_left.injective⟩,fun _=>Equiv.refl Bool⟩
def groupSource {d:ℕ} (base:Bank d (GBank d)→List Bool) (v:ℕ) (b:Fin d→ℕ):SampleGroupAttempt.Source d→List Bool
 | .level=>List.replicate v true
 | .count i=>List.replicate (b i) false
 | .residualCount=>base (.params .unary)
 | .residual=>base (.params .res)
 | k=>base (.group (.source k))
theorem projected_group {d:ℕ} (base:Bank d (GBank d)→List Bool) (tail out:List Bool) (v:ℕ) (b:Fin d→ℕ)
    (hBlank:∀k:GBank d,SampleGroupAttempt.keep k=false→base (.group k)=[]):
    project (groupLayout d) (decoded base tail .queue out v b)=SampleGroupAttempt.owners (groupSource base v b) out:=by
 funext k
 change List.map id _=_
 rw [List.map_id]
 cases k with
 | source k=>cases k <;> rfl
 | queue=>rfl
 | _=>apply hBlank;rfl
end SharpSparseBases.Algorithm.Binary.SampleOuterLoop
