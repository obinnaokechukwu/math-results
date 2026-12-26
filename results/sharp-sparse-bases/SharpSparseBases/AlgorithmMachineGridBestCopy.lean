module
public import SharpSparseBases.AlgorithmMachineGridSelectRankSource
public import SharpSparseBases.AlgorithmMachineCompactCopy
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridBestCopy
open Turing ConditionalTM2 StackLinker
inductive Field | pos | neg | rank deriving DecidableEq,Fintype,Repr
inductive Bank | current (f:Field) | best (f:Field) | work deriving DecidableEq,Fintype,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | copy (f:Field) (q:CompactCopy.Phase) | done
deriving DecidableEq,Repr
def next:Field→Phase | .pos=>.copy .neg .take | .neg=>.copy .rank .take | .rank=>.done
def pairNext:Field→Phase | .pos=>.copy .neg .take | _=>.done
def slot (f:Field):CompactCopy.Bank→Bank
  | .source=>.current f | .out=>.best f | .work=>.work
def layout (f:Field):Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨slot f,by intro i j h;cases i <;> cases j <;> simp_all [slot]⟩,fun _=>Equiv.refl Bool⟩
def machine (all:Bool):Phase→TM2.Stmt Alphabet Phase Reg
  | .copy f q=>relocate (layout f) (.copy f) (fun _=>if all then next f else pairNext f) (CompactCopy.machine q)
  | .done=>.halt
def cfg (p:Option Phase) (r:Reg) (s:Bank→List Bool):TM2.Cfg Alphabet Phase Reg:=⟨p,r,s⟩
def copied (s:Bank→List Bool) (f:Field):Bank→List Bool:=Function.update s (.best f) (s (.current f))
def owners (cur best:Field→List Bool):Bank→List Bool
  | .current f=>cur f
  | .best f=>best f
  | .work=>[]
theorem one (all:Bool) (s:Bank→List Bool) (f:Field) (r:Reg)
    (hb:s (.best f)=[]) (hw:s .work=[]):
    Ticks (TM2.step (machine all)) (2*(s (.current f)).length+3)
      (cfg (some (.copy f .take)) r s)
      (cfg (some (if all then next f else pairNext f)) none (copied s f)):=by
  let u:=s (.current f)
  have hc:=CompactCopy.encoded_copy u [] r
  simp only [List.append_nil] at hc
  have hs:Related (layout f) (.copy f) (fun _=>if all then next f else pairNext f)
      (CompactCopy.cfg .take r u [] []) (cfg (some (.copy f .take)) r s):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    cases j <;> simp [project,layout,slot,cfg,CompactCopy.cfg,CompactCopy.owners,u,hb,hw]
  obtain ⟨z,hz,hr,hframe⟩:=relocate_run (layout f) (.copy f) (fun _=>if all then next f else pairNext f)
    CompactCopy.machine (machine all) (fun _=>rfl) hc hs
  have he:z=cfg (some (if all then next f else pairNext f)) none (copied s f):=by
    rcases z with ⟨p,v,stk⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (if all then next f else pairNext f) at hp;change v=none at hv
    subst p;subst v;congr 1;funext k
    by_cases h:∃j,(layout f).slot j=k
    · obtain ⟨j,rfl⟩:=h
      have hh:=congrFun hpr j
      cases j <;> simp [project,layout,slot,CompactCopy.owners,copied,u,hw] at hh ⊢ <;> exact hh
    · have hh:=hframe k (fun j e=>h ⟨j,e.symm⟩)
      have hneq:k≠.best f:=fun e=>h ⟨.out,e.symm⟩
      simpa [cfg,copied,hneq] using hh
  exact he ▸ hz
theorem encoded_pair (cur best:Field→List Bool) (r:Reg)
    (hpos:best .pos=[]) (hneg:best .neg=[]):
    Ticks (TM2.step (machine false)) (2*(cur .pos).length+2*(cur .neg).length+7)
      (cfg (some (.copy .pos .take)) r (owners cur best))
      (cfg none none (owners cur (fun f=>if f=.rank then best f else cur f))) :=by
  let s:=owners cur best
  have h₁:=one false s .pos r hpos rfl
  have h₂:=one false (copied s .pos) .neg none hneg rfl
  change Ticks (TM2.step (machine false)) (2*(cur .neg).length+3) _ _ at h₂
  have h₃:TM2.step (machine false) (cfg (some .done) none (copied (copied s .pos) .neg))=
      some (cfg none none (copied (copied s .pos) .neg)):=rfl
  have he:copied (copied s .pos) .neg=owners cur (fun f=>if f=.rank then best f else cur f):=by
    funext k;cases k with | current f=>rfl | best f=>cases f <;> rfl | work=>rfl
  rw [he] at h₃
  have hh:=ticks_join (ticks_join h₁ h₂) (ticks_one (show TM2.step (machine false) (cfg (some .done) none (copied (copied s .pos) .neg))=some (cfg none none (copied (copied s .pos) .neg)) from rfl))
  rw [he] at hh
  convert hh using 1; dsimp [s,owners,copied]; omega
theorem encoded_first (cur:Field→List Bool) (r:Reg):
    Ticks (TM2.step (machine true)) (2*(cur .pos).length+2*(cur .neg).length+2*(cur .rank).length+10)
      (cfg (some (.copy .pos .take)) r (owners cur (fun _=>[])))
      (cfg none none (owners cur cur)):=by
  let s:=owners cur (fun _=>[])
  have h₁:=one true s .pos r rfl rfl
  have h₂:=one true (copied s .pos) .neg none rfl rfl
  have h₃:=one true (copied (copied s .pos) .neg) .rank none rfl rfl
  change Ticks (TM2.step (machine true)) (2*(cur .neg).length+3) _ _ at h₂
  change Ticks (TM2.step (machine true)) (2*(cur .rank).length+3) _ _ at h₃
  have h₄:TM2.step (machine true) (cfg (some .done) none (copied (copied (copied s .pos) .neg) .rank))=
      some (cfg none none (copied (copied (copied s .pos) .neg) .rank)):=rfl
  have he:copied (copied (copied s .pos) .neg) .rank=owners cur cur:=by
    funext k;cases k with | current f=>rfl | best f=>cases f <;> rfl | work=>rfl
  have hh:=ticks_join (ticks_join (ticks_join h₁ h₂) h₃) (ticks_one h₄)
  rw [he] at hh
  convert hh using 1; dsimp [s,owners,copied]; omega
end SharpSparseBases.Algorithm.Binary.GridBestCopy
