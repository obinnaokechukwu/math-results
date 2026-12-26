module
public import SharpSparseBases.AlgorithmMachineCompactCopy
import Mathlib.Tactic
/-! A source-preserving physical copy with a fixed finite symbol map
during restore; literal adaptation of the project's CompactCopy.
For unary normalization f is constant false. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.MappedCompactCopy
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CompactCopy
def machine (f:Bool→Bool) : Phase→Stmt
  | .take=>get .source (.branch Option.isSome (put .work (go .take)) (go .restore))
  | .restore=>get .work (.branch Option.isSome (put .source (.push .out (fun x=>f (x.getD false)) (go .restore))) (go .done))
  | .done=>.halt

theorem stack_calls (f:Bool→Bool) (p : Phase) : stackCalls (machine f p)≤3 := by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
private theorem takeStep (f:Bool→Bool) (x : Bool) (s work out : List Bool) (r : Reg) :
    TM2.step (machine f) (cfg .take r (x::s) work out)=some (cfg .take (some x) s (x::work) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,CompactCopy.get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem takeRun (f:Bool→Bool) (s work out : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step (machine f)) s.length (cfg .take r s work out)
      (cfg .take z [] (s.reverse++work) out) := by
  induction s generalizing r work with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::work) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (takeStep f x xs work out r) hz⟩

set_option linter.unusedSimpArgs false in
private theorem restoreStep (f:Bool→Bool) (x : Bool) (s work out : List Bool) (r : Reg) :
    TM2.step (machine f) (cfg .restore r s (x::work) out)=
      some (cfg .restore (some x) (x::s) work (f x::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,CompactCopy.get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem restoreRun (f:Bool→Bool) (s work out : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step (machine f)) work.length (cfg .restore r s work out)
      (cfg .restore z (work.reverse++s) [] (work.reverse.map f++out)) := by
  induction work generalizing r s out with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::s) (f x::out) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc] using Ticks.cons (restoreStep f x s xs out r) hz⟩

theorem encoded_copy (f:Bool→Bool) (s out : List Bool) (r : Reg) :
    Ticks (TM2.step (machine f)) (2*s.length+3) (cfg .take r s [] out)
      ⟨none,none,owners s [] (s.map f++out)⟩ := by
  obtain ⟨v₁,h₁⟩:=takeRun f s [] out r
  simp only [List.append_nil] at h₁
  have h₂ : TM2.step (machine f) (cfg .take v₁ [] s.reverse out)=some (cfg .restore none [] s.reverse out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,CompactCopy.get,put,go]
  obtain ⟨v₃,h₃⟩:=restoreRun f [] s.reverse out none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h₃
  have h₄ : TM2.step (machine f) (cfg .restore v₃ s [] (s.map f++out))=some (cfg .done none s [] (s.map f++out)) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,CompactCopy.get,put,go]
  have h₅ : TM2.step (machine f) (cfg .done none s [] (s.map f++out))=some ⟨none,none,owners s [] (s.map f++out)⟩:=rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) h₃) (ticks_one h₄)) (ticks_one h₅)
  convert ht using 1;omega

end SharpSparseBases.Algorithm.Binary.MappedCompactCopy
