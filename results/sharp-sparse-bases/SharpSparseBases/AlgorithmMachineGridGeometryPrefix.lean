module
public import SharpSparseBases.AlgorithmMachineGridGeometryAlias
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridGeometryAlias
open Turing ConditionalTM2 StackLinker
inductive PrefixPhase (P:Type) | run (p:P) | done (flag:Bool)
abbrev PrefixCfg (d J M:ℕ) (G P:Type):=TM2.Cfg (Alphabet (d:=d) (J:=J) (M:=M) (G:=G)) (PrefixPhase P) Reg
abbrev PrefixStmt (d J M:ℕ) (G P:Type):=TM2.Stmt (Alphabet (d:=d) (J:=J) (M:=M) (G:=G)) (PrefixPhase P) Reg

def prefixMachine {d J M:ℕ} {G P:Type} (which:G→Option (Fin M))
    (hinj:∀i j k,which i=some k→which j=some k→i=j)
    (child:P→TM2.Stmt (fun _ : G=>Bool) P Reg):PrefixPhase P→PrefixStmt d J M G P
  | .run p=>relocate (layout d J M which hinj) .run (fun r=>.done (r.getD false)) (child p)
  | .done b=>.load (fun _=>some b) .halt

def cfg {d J M:ℕ} {G P:Type} (p:Option (PrefixPhase P)) (r:Reg)
    (par:GridJobIteration.Bank d J M→List Bool) (which:G→Option (Fin M)) (scratch:G→List Bool):PrefixCfg d J M G P:=
  ⟨p,r,owners par which scratch⟩

theorem prefix_encoded {d J M:ℕ} {G P:Type} [DecidableEq G] (which:G→Option (Fin M))
    (hinj:∀i j k,which i=some k→which j=some k→i=j)
    (child:P→TM2.Stmt (fun _ : G=>Bool) P Reg) (p:P) (r:Reg) (b:Bool) (t:ℕ)
    (par:GridJobIteration.Bank d J M→List Bool) (scratch childStacks:G→List Bool)
    (h:∀j,match which j with | some i=>par (cursorSlot i)=childStacks j | none=>scratch j=childStacks j)
    (hc:Ticks (TM2.step child) t ⟨some p,r,childStacks⟩ ⟨none,some b,childStacks⟩):
    Ticks (TM2.step (prefixMachine which hinj child)) (t+1)
      (cfg (some (.run p)) r par which scratch)
      (cfg none (some b) par which scratch):=by
  have hb:Related (layout d J M which hinj) .run (fun r=>.done (r.getD false))
      (⟨some p,r,childStacks⟩:TM2.Cfg (fun _ : G=>Bool) P Reg)
      (cfg (some (.run p)) r par which scratch):=by
    refine ⟨rfl,rfl,?_⟩
    exact projection which hinj par scratch childStacks h
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (layout d J M which hinj) .run (fun r=>.done (r.getD false))
    child (prefixMachine which hinj child) (fun _=>rfl) hc hb
  have he:z=cfg (some (.done b)) (some b) par which scratch:=by
    rcases z with ⟨p',v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p'=some (.done b) at hp;change v=some b at hv
    subst p';subst v;congr 1;funext k
    have pr:=projection which hinj par scratch childStacks h
    have H (j:G):st (slot which j)=owners par which scratch (slot which j):=by
      have hh:=congrFun hpr j
      change project (layout d J M which hinj) st j=childStacks j at hh
      rw [←pr] at hh
      change (st (slot which j)).map id=(owners par which scratch (slot which j)).map id at hh
      simpa using hh
    classical
    by_cases hk:∃j,k=slot which j
    · obtain ⟨j,rfl⟩:=hk;exact H j
    · exact hf k (fun j e=>hk ⟨j,e⟩)
  have hhalt:TM2.step (prefixMachine which hinj child) (cfg (some (.done b)) (some b) par which scratch)=
      some (cfg none (some b) par which scratch):=rfl
  exact ticks_join (he ▸ hz) (ticks_one hhalt)
end SharpSparseBases.Algorithm.Binary.GridGeometryAlias
