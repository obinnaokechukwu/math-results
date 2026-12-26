module
public import SharpSparseBases.AlgorithmMachineRoundFeedbackSource
public import SharpSparseBases.AlgorithmMachineResidualCheck
import Mathlib.Tactic
/-! Actual finite control for repeated adaptive feedback. The generator
is a physical child with finite control, not an input list of future
rounds. The scheduler tests and restores the real current residual,
launches that child only when a target remains, executes the actual
feedback kernel, swaps physical current/residual owners by one flag,
and checks again. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveScheduler
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Phase (G:Type) | check (side:Bool) (q:ResidualCheck.Phase) |
  reset (side:Bool) | generate (side:Bool) (q:G) | feedback (side:Bool) (q:RoundFeedbackKernel.Phase) | done (side:Bool)
deriving DecidableEq,Repr
abbrev Alphabet {B:Type} (_:B):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (B G:Type):=TM2.Cfg (@Alphabet B) (Phase G) Register
abbrev Stmt (B G:Type):=TM2.Stmt (@Alphabet B) (Phase G) Register
instance (G:Type):Inhabited (Phase G):=⟨.check false (.scan false)⟩
variable {B G:Type} [DecidableEq B]
def idLayout:Layout (@Alphabet B) (@Alphabet B):=⟨(Equiv.refl B).toEmbedding,fun _=>Equiv.refl Bool⟩
def afterCheck (side:Bool) (v:Register):Phase G:=if v.getD false then .reset side else .done side
def machine (checkLayout:Bool→Layout ResidualCheck.Alphabet (@Alphabet B))
    (roundLayout:Layout RoundFeedbackKernel.Alphabet (@Alphabet B))
    (gen:Bool→G→TM2.Stmt (@Alphabet B) G Register) (start:Bool→G):Phase G→Stmt B G
  | .check side q=>relocate (checkLayout side) (Phase.check side) (afterCheck side) (ResidualCheck.machine q)
  | .reset side=>.load (fun _=>none) (.goto fun _=>.generate side (start side))
  | .generate side q=>relocate idLayout (Phase.generate side) (fun _=>.feedback side (.seed side)) (gen side q)
  | .feedback side q=>relocate roundLayout (Phase.feedback side) (fun _=>.check (!side) (.scan false)) (RoundFeedbackKernel.machine q)
  | .done _=>.load (fun _=>none) .halt
def cfg (p:Option (Phase G)) (v:Register) (s:B→List Bool):Cfg B G:=⟨p,v,s⟩
variable (cl:Bool→Layout ResidualCheck.Alphabet (@Alphabet B)) (rl:Layout RoundFeedbackKernel.Alphabet (@Alphabet B))
variable (gen:Bool→G→TM2.Stmt (@Alphabet B) G Register) (start:Bool→G)
theorem checkRun (side:Bool) (r:List Bool) (s:B→List Bool)
    (h:project (cl side) s=(ResidualCheck.cfg (some (.scan false)) none r []).stk):
    Ticks (TM2.step (machine cl rl gen start)) (2*r.length+3)
      (cfg (some (.check side (.scan false))) none s)
      (cfg (some (afterCheck side (some (r.any id)))) (some (r.any id)) s):=by
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next (cl side) (Phase.check side) (afterCheck side)
    ResidualCheck.machine (machine cl rl gen start) (fun _=>rfl) (ResidualCheck.encoded r)
    (b:=cfg (some (.check side (.scan false))) none s) (by exact ⟨rfl,rfl,h⟩)
  have he:t=s:=by
    funext j
    by_cases hj:∃k,j=(cl side).slot k
    · obtain ⟨k,rfl⟩:=hj
      have H:=congrFun hp k
      have H':=congrFun h k
      have HM:List.map ((cl side).symbols k).symm (t ((cl side).slot k))=
        List.map ((cl side).symbols k).symm (s ((cl side).slot k)):=H.trans H'.symm
      have Hr:=congrArg (List.map ((cl side).symbols k)) HM
      simpa [List.map_map,Function.comp_def] using Hr
    · exact hf j (fun k hk=>hj ⟨k,hk⟩)
  rw [he] at ht
  exact ht
theorem resetRun (side:Bool) (s:B→List Bool):
    Ticks (TM2.step (machine cl rl gen start)) 1
      (cfg (some (.reset side)) (some true) s) (cfg (some (.generate side (start side))) none s):=ticks_one rfl
theorem generatorRun (side:Bool) (s z:B→List Bool) (n:ℕ)
    (h:Ticks (TM2.step (gen side)) n ⟨some (start side),none,s⟩ ⟨none,none,z⟩):
    Ticks (TM2.step (machine cl rl gen start)) n
      (cfg (some (.generate side (start side))) none s) (cfg (some (.feedback side (.seed side))) none z):=by
  obtain ⟨t,ht,hp,_⟩:=halt_to_next idLayout (Phase.generate side) (fun _=>.feedback side (.seed side))
    (gen side) (machine cl rl gen start) (fun _=>rfl) h
    (b:=cfg (some (.generate side (start side))) none s)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have he:t=z:=by funext k;have H:=congrFun hp k;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  rw [he] at ht
  exact ht
theorem feedbackRun (side:Bool) (s:B→List Bool) {n:ℕ} {s0 s1:RoundFeedbackKernel.Bank→List Bool}
    (h:Ticks (TM2.step RoundFeedbackKernel.machine) n
      (RoundFeedbackKernel.cfg (some (.seed side)) none s0) (RoundFeedbackKernel.cfg none none s1))
    (hs:project rl s=s0):
    ∃ t,Ticks (TM2.step (machine cl rl gen start)) n
      (cfg (some (.feedback side (.seed side))) none s) (cfg (some (.check (!side) (.scan false))) none t) ∧
      project rl t=s1 ∧ (∀ j,(∀k,j≠rl.slot k)→t j=s j):=
  halt_to_next rl (Phase.feedback side) (fun _=>.check (!side) (.scan false)) RoundFeedbackKernel.machine
    (machine cl rl gen start) (fun _=>rfl) h (b:=cfg (some (.feedback side (.seed side))) none s) (by exact ⟨rfl,rfl,hs⟩)
theorem endRun (side:Bool) (s:B→List Bool):
    Ticks (TM2.step (machine cl rl gen start)) 1 (cfg (some (.done side)) (some false) s) (cfg none none s):=ticks_one rfl
end SharpSparseBases.Algorithm.Binary.AdaptiveScheduler
