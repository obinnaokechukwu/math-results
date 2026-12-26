module
public import SharpSparseBases.AlgorithmMachineCellMarkPenalty
public import SharpSparseBases.AlgorithmMachineFiniteFanout
import Mathlib.Tactic

/-! Actual penalty-context preparation by finite fanout from retained
unary descriptor indices. The original y-major mark table has one
owner, not a duplicate. All disposable child rank/scratch banks
begin empty and are filled by real copy transitions. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PenaltyContext
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
abbrev Bank:=CellMarkPenalty.Bank
def tableBank:Bank:=.read (.dense .table)
def keep (b:Bank):Bool:=decide (b=tableBank)
abbrev K:=Fintype.card (FiniteDrain.Scratch keep)
noncomputable def slots:Fin K→Bank:=FiniteDrain.scratchSlots keep
def route:Bank→Fin 8
  | .read .row=>1
  | .read (.address .radix)=>2
  | .read (.address .digit)=>3
  | .read (.dense (.horner .radix))=>4
  | .digitD=>5
  | .i=>6
  | .j=>7
  | _=>0
def src (x N a C d i j:ℕ):Fin 8→List Bool:=
  ![[],List.replicate x false,List.replicate N false,List.replicate a false,List.replicate C false,
    List.replicate d false,List.replicate i false,List.replicate j false]
def persistent (data:List Bool) (b:Bank):List Bool:=if b=tableBank then data else []
noncomputable def routes:Fin K→Fin 8:=fun i=>route (slots i)
noncomputable def machine:=FiniteFanout.machine slots (FiniteDrain.scratchSlots_inj keep) routes
theorem Kpos:0<K:=by
  classical
  exact Fintype.card_pos_iff.mpr ⟨⟨.i,rfl⟩⟩
theorem prepared (x N a C d i j:ℕ) (data:List Bool) (b:Bank) (hb:keep b=false):
    src x N a C d i j (route b)=(CellMarkPenalty.input x N a d C i j data).stk b:=by
  cases b with
  | i | j | digitD | markD=>rfl
  | read b=>cases b with
    | address q=>cases q <;> rfl
    | dense q=>cases q with
      | horner h=>cases h <;> rfl
      | table=>exact False.elim (by contradiction)
      | _=>rfl
    | _=>rfl
theorem persistent_empty (data:List Bool) (b:Bank) (hb:keep b=false):persistent data b=[]:=by
  by_cases h:b=tableBank
  · subst b; simp [keep] at hb
  · simp [persistent,h]
theorem encoded_setup (x N a C d i j:ℕ) (data:List Bool):
    ∃ z,Ticks (TM2.step machine)
      (LocalRouteCopy.priceFrom routes ⟨0,Kpos⟩ (src x N a C d i j))
      (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase K))) none (persistent data) (src x N a C d i j)) z ∧
      z.l=some .done ∧ z.var=none ∧
      (∀ b,z.stk (.child b)=(CellMarkPenalty.input x N a d C i j data).stk b) ∧
      (∀ r,z.stk (.source r)=src x N a C d i j r) ∧ z.stk .work=[] :=by
  obtain ⟨z,h,hl,hv,hchild,hframe,hsrc,hwork⟩:=FiniteFanout.encoded_active slots (FiniteDrain.scratchSlots_inj keep)
    routes (persistent data) (src x N a C d i j) Kpos
    (fun q=>persistent_empty data (slots q) ((FiniteDrain.scratchSlots_exact keep (slots q)).mp ⟨q,rfl⟩))
  refine ⟨z,h,hl,hv,?_,hsrc,hwork⟩
  intro b
  by_cases hb:keep b=false
  · obtain ⟨q,hq⟩:=(FiniteDrain.scratchSlots_exact keep b).mpr hb
    rw [hq]
    change z.stk (.child (slots q))=(CellMarkPenalty.input x N a d C i j data).stk (slots q)
    rw [hchild]
    exact prepared x N a C d i j data (slots q) ((FiniteDrain.scratchSlots_exact keep (slots q)).mp ⟨q,rfl⟩)
  · have hkeep:b=tableBank:=by
      by_contra h
      exact hb (by simp [keep,h])
    subst b
    have h:=hframe tableBank (by intro q e;have hn:=(FiniteDrain.scratchSlots_exact keep (slots q)).mp ⟨q,rfl⟩;rw [←e] at hn;exact hb hn)
    exact h
end SharpSparseBases.Algorithm.Binary.PenaltyContext
