module
public import SharpSparseBases.AlgorithmMachineBooleanExactLink
import Mathlib.Tactic
/-! Proof-only exact frame reconstruction from a child terminal state.
No machine uses this function: relocation executes actual child steps,
and the proof computes the known projection and unchanged outside frame. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.StackLinker
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
def patch {K B:Type} [DecidableEq B] (slot:K→B) (back:B→K) (u:B→List Bool) (v:K→List Bool):B→List Bool:=
  fun j=>if slot (back j)=j then v (back j) else u j
theorem patch_at {K B:Type} [DecidableEq B] (slot:K→B) (back:B→K) (h:Function.LeftInverse back slot)
    (u:B→List Bool) (v:K→List Bool) (j:K):patch slot back u v (slot j)=v j:=by
  simp [patch,h j]
theorem patch_other {K B:Type} [DecidableEq B] (slot:K→B) (back:B→K) (u:B→List Bool) (v:K→List Bool)
    (j:B) (h:∀k,j≠slot k):patch slot back u v j=u j:=by
  simp [patch,(h (back j)).symm]
theorem patch_project {K B:Type} [DecidableEq B] (slot:K→B) (back:B→K) (h:Function.LeftInverse back slot)
    (u:B→List Bool) (v:K→List Bool):
    project (⟨⟨slot,h.injective⟩,fun _=>Equiv.refl Bool⟩:Layout (fun _:K=>Bool) (fun _:B=>Bool))
      (patch slot back u v)=v:=by
  funext j
  change (patch slot back u v (slot j)).map id=v j
  rw [List.map_id,patch_at slot back h]
theorem patched_run {K B P Q:Type} [DecidableEq K] [DecidableEq B]
    (slot:K→B) (back:B→K) (hLeft:Function.LeftInverse back slot)
    (tag:P→Q) (finish:Option Bool→Q)
    (child:P→TM2.Stmt (fun _:K=>Bool) P (Option Bool)) (parent:Q→TM2.Stmt (fun _:B=>Bool) Q (Option Bool))
    (hcode:∀p,parent (tag p)=relocate ⟨⟨slot,hLeft.injective⟩,fun _=>Equiv.refl Bool⟩ tag finish (child p))
    (p:P) (u:B→List Bool) (s z:K→List Bool) (r v:Option Bool) (n:ℕ)
    (hView:∀j,u (slot j)=s j)
    (h:Ticks (TM2.step child) n ⟨some p,r,s⟩ ⟨none,v,z⟩):
    Ticks (TM2.step parent) n ⟨some (tag p),r,u⟩ ⟨some (finish v),v,patch slot back u z⟩:=by
  let e:Layout (fun _:K=>Bool) (fun _:B=>Bool):=⟨⟨slot,hLeft.injective⟩,fun _=>Equiv.refl Bool⟩
  apply exact_handoff e tag finish child parent hcode h
  · refine ⟨rfl,rfl,?_⟩;funext j;change (u (slot j)).map id=s j;rw [List.map_id,hView]
  · exact patch_project slot back hLeft u z
  · exact patch_other slot back u z
end SharpSparseBases.Algorithm.Binary.StackLinker
