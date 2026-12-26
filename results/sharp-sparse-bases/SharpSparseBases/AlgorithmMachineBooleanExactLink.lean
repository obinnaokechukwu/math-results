module
public import SharpSparseBases.AlgorithmMachineStackLinker
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.StackLinker
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
theorem exact_handoff {B H P Q:Type} [DecidableEq B] [DecidableEq H]
    (e:Layout (fun _:B=>Bool) (fun _:H=>Bool))
    (tag:P→Q) (finish:Option Bool→Q)
    (child:P→TM2.Stmt (fun _:B=>Bool) P (Option Bool))
    (parent:Q→TM2.Stmt (fun _:H=>Bool) Q (Option Bool))
    (hcode:∀ p,parent (tag p)=relocate e tag finish (child p))
    {n:ℕ} {a:TM2.Cfg (fun _:B=>Bool) P (Option Bool)} {r:Option Bool} {s:B→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,r,s⟩)
    {p:Q} {u v:H→List Bool}
    (hr:Related e tag finish a ⟨some p,a.var,u⟩)
    (hp:project e v=s)
    (hf:∀ b,(∀ j,b≠e.slot j)→v b=u b):
    Ticks (TM2.step parent) n ⟨some p,a.var,u⟩ ⟨some (finish r),r,v⟩:=by
  obtain ⟨w,hw,hwP,hwF⟩:=halt_to_next e tag finish child parent hcode h hr
  have he:w=v:=by
    funext b
    by_cases hb:∃ j,b=e.slot j
    · obtain ⟨j,rfl⟩:=hb
      have h' := (congrFun hwP j).trans (congrFun hp j).symm
      have h'' := congrArg (List.map (e.symbols j)) h'
      simpa [project,List.map_map,Function.comp_def] using h''
    · exact (hwF b (fun j d=>hb ⟨j,d⟩)).trans (hf b (fun j d=>hb ⟨j,d⟩)).symm
  rw [he] at hw
  exact hw
end SharpSparseBases.Algorithm.Binary.StackLinker
