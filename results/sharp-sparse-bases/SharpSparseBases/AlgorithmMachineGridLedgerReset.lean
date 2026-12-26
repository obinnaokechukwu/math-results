module
public import SharpSparseBases.AlgorithmMachineGridSourceMasterRestored
public import SharpSparseBases.AlgorithmMachineFiniteDrainInventory
public import SharpSparseBases.AlgorithmMachineCompactCopy
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridLedgerReset
open Turing ConditionalTM2 StackLinker GridSharedScore
inductive Bank | zero | one | ledger (b:Bool) (c:Component) | work
deriving DecidableEq,Fintype,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
def keep:Bank→Bool | .zero | .one=>true | _=>false
abbrev D:=Fintype.card (FiniteDrain.Scratch keep)
inductive Phase | clear (q:FiniteDrain.Phase D) | copy (c:Component) (q:CompactCopy.Phase) | done
def copyNext:Component→Phase
  | .den=>.copy .pos .take | .pos=>.copy .neg .take | .neg=>.done
def drainLayout:Layout (FiniteDrain.Alphabet (B:=Bank)) Alphabet:=⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def copySlot (c:Component):CompactCopy.Bank→Bank
  | .source=>if c=.den then .one else .zero
  | .out=>.ledger false c
  | .work=>.work
def copyLayout (c:Component):Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot c,by cases c <;> decide⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→TM2.Stmt Alphabet Phase Reg
  | .clear q=>relocate drainLayout .clear (fun _=>.copy .den .take) (FiniteDrain.machine (FiniteDrain.scratchSlots keep) q)
  | .copy c q=>relocate (copyLayout c) (.copy c) (fun _=>copyNext c) (CompactCopy.machine q)
  | .done=>.halt
def cfg (q:Option Phase) (r:Reg) (s:Bank→List Bool):TM2.Cfg Alphabet Phase Reg:=⟨q,r,s⟩
def cleared (s:Bank→List Bool):Bank→List Bool:=fun k=>if keep k then s k else []
def copied (s:Bank→List Bool) (c:Component):Bank→List Bool:=
  Function.update s (.ledger false c) (s (if c=.den then .one else .zero))
def final (s:Bank→List Bool):Bank→List Bool:=
  copied (copied (copied (cleared s) .den) .pos) .neg
theorem clear_run (s:Bank→List Bool) (r:Reg) (w:ℕ) (h:∀k,(s k).length≤w):
    ∃ t≤Fintype.card Bank*(w+1)+1,
      Ticks (TM2.step machine) t (cfg (some (.clear (FiniteDrain.start D))) r s)
        (cfg (some (.copy .den .take)) none (cleared s)):=by
  obtain ⟨t,ht,z,hc,hl,hv,hs⟩:=FiniteDrain.actual_clear keep s r w h
  have hz:z=FiniteDrain.cfg none none (cleared s):=by
    rcases z with ⟨p,v,stk⟩
    change p=none at hl;change v=none at hv
    subst p;subst v
    congr 1;funext k;exact hs k
  rw [hz] at hc
  have hb:Related drainLayout Phase.clear (fun _=>.copy .den .take)
      (FiniteDrain.cfg (some (FiniteDrain.start D)) r s) (cfg (some (.clear (FiniteDrain.start D))) r s):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (s k).map id=s k;simp
  obtain ⟨y,hy,hr,hf⟩:=relocate_run drainLayout Phase.clear (fun _=>.copy .den .take)
    (FiniteDrain.machine (FiniteDrain.scratchSlots keep)) machine (fun _=>rfl) hc hb
  have he:y=cfg (some (.copy .den .take)) none (cleared s):=by
    rcases y with ⟨p,v,stk⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (.copy .den .take) at hp;change v=none at hv
    subst p;subst v;congr 1;funext k
    have e:=congrFun hpr k
    change (stk k).map id=cleared s k at e
    simpa using e
  exact ⟨t,ht,he ▸ hy⟩
theorem copy_run (s:Bank→List Bool) (c:Component) (r:Reg)
    (hout:s (.ledger false c)=[]) (hwork:s .work=[]):
    Ticks (TM2.step machine) (2*(s (if c=.den then .one else .zero)).length+3)
      (cfg (some (.copy c .take)) r s) (cfg (some (copyNext c)) none (copied s c)):=by
  let val:=s (if c=.den then .one else .zero)
  have hc:=CompactCopy.encoded_copy val [] r
  simp only [List.append_nil] at hc
  have hb:Related (copyLayout c) (.copy c) (fun _=>copyNext c)
      (CompactCopy.cfg .take r val [] []) (cfg (some (.copy c .take)) r s):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    cases j <;> simp [project,copyLayout,copySlot,CompactCopy.cfg,CompactCopy.owners,cfg,val,hout,hwork]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (copyLayout c) (.copy c) (fun _=>copyNext c)
    CompactCopy.machine machine (fun _=>rfl) hc hb
  have e:z=cfg (some (copyNext c)) none (copied s c):=by
    rcases z with ⟨p,v,stk⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (copyNext c) at hp;change v=none at hv
    subst p;subst v;congr 1;funext k
    by_cases he:∃j,(copyLayout c).slot j=k
    · obtain ⟨j,rfl⟩:=he
      have hh:=congrFun hpr j
      cases c <;> cases j <;> simp [project,copyLayout,copySlot,CompactCopy.owners,copied,val,hwork] at hh ⊢ <;> exact hh
    · have hh:=hf k (fun j e=>he ⟨j,e.symm⟩)
      have hneq:k≠.ledger false c:=fun h=>he ⟨.out,h.symm⟩
      simpa [cfg,copied,hneq] using hh
  exact e ▸ hz
theorem encoded (s:Bank→List Bool) (r:Reg) (w:ℕ) (h:∀k,(s k).length≤w):
    ∃ t≤Fintype.card Bank*(w+1)+6*w+11,
      Ticks (TM2.step machine) t (cfg (some (.clear (FiniteDrain.start D))) r s) (cfg none none (final s)):=by
  obtain ⟨t,ht,h₀⟩:=clear_run s r w h
  have h₁:=copy_run (cleared s) .den none rfl rfl
  have h₂:=copy_run (copied (cleared s) .den) .pos none rfl rfl
  have h₃:=copy_run (copied (copied (cleared s) .den) .pos) .neg none rfl rfl
  have h₄:TM2.step machine (cfg (some .done) none (final s))=some (cfg none none (final s)):=rfl
  change Ticks (TM2.step machine) (2*(s .one).length+3) _ _ at h₁
  change Ticks (TM2.step machine) (2*(s .zero).length+3) _ _ at h₂ h₃
  exact ⟨_,by have h1:=h .one;have h0:=h .zero;omega,ticks_join (ticks_join (ticks_join (ticks_join h₀ h₁) h₂) h₃) (ticks_one h₄)⟩
theorem final_frame (s:Bank→List Bool) (k:Bank):final s k=
    match k with
    | .zero=>s .zero
    | .one=>s .one
    | .ledger false .den=>s .one
    | .ledger false _=>s .zero
    | _=>[]:=by
  cases k <;> try rfl
  rename_i b c
  cases b <;> cases c <;> rfl
end SharpSparseBases.Algorithm.Binary.GridLedgerReset
