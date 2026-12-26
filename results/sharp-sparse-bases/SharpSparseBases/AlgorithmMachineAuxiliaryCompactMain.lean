module
public import SharpSparseBases.AlgorithmMachineAuxiliaryCompactBootstrap
public import SharpSparseBases.AlgorithmMachineCompactWidthSeed
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
noncomputable section
open Turing StackLinker CountedStackCompiler ConditionalTM2
open AdaptiveFamilyCompose AdaptiveRationalHost CompactWidthHorner
abbrev FinalL (d:ℕ):ℕ:=(CompactIngress.widthPoly (d+2)).natDegree+1
abbrev HostG (d:ℕ):Type:=AdaptiveFamilyCompose.Phase d (PivotPhase d) (SamplePhase d)
abbrev HostPhase (d:ℕ):Type:=AuxiliaryIngress.Phase d (HostG d)
abbrev HostBank (d:ℕ):Type:=AuxiliaryIngress.Bank (d:=d) (X:=ActualFrame d)
inductive MainBank (d:ℕ) | boot (j:BootBank d) | sizeSaved | calc (j:CompactWidthSeed.B (FinalL d))
 | pad (j:CompactPad.Bank) | host (j:HostBank d)
 deriving DecidableEq,Fintype
abbrev MainAlphabet {d:ℕ} (_:MainBank d):Type:=Bool
inductive MainPhase (d:ℕ) | boot (p:BootPhase d) | size (p:SizePhase d)
 | calc (p:CompactWidthSeed.Phase (FinalL d)) | pad (p:CompactPad.Phase (d+4))
 | host (p:HostPhase d) | done
 deriving Fintype
abbrev MainCfg d:=TM2.Cfg (@MainAlphabet d) (MainPhase d) (Option Bool)
abbrev MainStmt d:=TM2.Stmt (@MainAlphabet d) (MainPhase d) (Option Bool)
def mainBootLayout (d:ℕ):Layout (@BootAlphabet d) (@MainAlphabet d):=
 ⟨⟨MainBank.boot,fun _ _ e=>MainBank.boot.inj e⟩,fun _=>Equiv.refl Bool⟩
def mainSizeSlot {d:ℕ}:SizeBank→MainBank d
 | .size=>.boot (sizeOwner d) | .log=>.boot (logOwner d) | .saved=>.sizeSaved
def mainSizeLayout (d:ℕ):Layout SizeAlphabet (@MainAlphabet d):=
 ⟨⟨mainSizeSlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def mainCalcSlot {d:ℕ} (k:CompactWidthSeed.B (FinalL d)):MainBank d:=
  if k=.source (sizeKey (FinalL d)) then .boot (sizeOwner d) else .calc k
theorem mainCalc_inj {d:ℕ}:Function.Injective (mainCalcSlot (d:=d)):=by
 intro a b h
 by_cases ha:a=.source (sizeKey (FinalL d)) <;> by_cases hb:b=.source (sizeKey (FinalL d))
 · exact ha.trans hb.symm
 · simp [mainCalcSlot,ha,hb] at h
 · simp [mainCalcSlot,ha,hb] at h
 · simpa [mainCalcSlot,ha,hb] using h
def mainCalcLayout (d:ℕ):Layout (CompactWidthSeed.A (FinalL d)) (@MainAlphabet d):=
 ⟨⟨mainCalcSlot,mainCalc_inj⟩,fun _=>Equiv.refl Bool⟩
def auxStream (d:ℕ):HostBank d:=.inl (AuxiliaryIngress.streamKey d)
def mainPadSlot {d:ℕ}:CompactPad.Bank→MainBank d
 | .stream=>.boot .raw
 | .width=>.calc (.source (widthKey (FinalL d)))
 | .out=>.host (auxStream d)
 | k=>.pad k
def mainPadLayout (d:ℕ):Layout CompactPad.Alphabet (@MainAlphabet d):=
 ⟨⟨mainPadSlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def mainHostLayout (d:ℕ):Layout (AuxiliaryIngress.Alphabet (d:=d) (X:=ActualFrame d)) (@MainAlphabet d):=
 ⟨⟨MainBank.host,fun _ _ e=>MainBank.host.inj e⟩,fun _=>Equiv.refl Bool⟩
def hostStart (d:ℕ):HostPhase d:=.ingress (.run (.header (RawHeader.phaseAt (d+4) 0)))
noncomputable def mainMachine (d:ℕ):MainPhase d→MainStmt d
 | .boot p=>relocate (mainBootLayout d) MainPhase.boot (fun _=>.size .seed) (bootMachine d p)
 | .size p=>relocate (mainSizeLayout d) MainPhase.size (fun _=>.calc (CompactWidthSeed.phaseAt (FinalL d) 0)) (sizeMachine d p)
 | .calc p=>relocate (mainCalcLayout d) MainPhase.calc (fun _=>.pad (CompactPad.headerAt (d+4) 0))
    (CompactWidthSeed.machine (CompactIngress.widthPoly (d+2)) p)
 | .pad p=>relocate (mainPadLayout d) MainPhase.pad (fun _=>.host (hostStart d)) (CompactPad.machine p)
 | .host p=>relocate (mainHostLayout d) MainPhase.host (fun _=>.done) (actualAuxiliaryMachine d p)
 | .done=>.halt
def mainInput (d:ℕ) (raw:List Bool):MainCfg d:=⟨some (.boot (.copy (.read false))),none,fun
 | .boot j=>(bootInput d raw).stk j | _=>[]⟩
def afterBoot {d:ℕ} (z:BootBank d→List Bool):MainCfg d:=⟨some (.size .seed),none,fun
 | .boot j=>z j | _=>[]⟩
theorem boot_attach {d:ℕ} (raw:List Bool) (z:BootBank d→List Bool) (n:ℕ)
  (h:Ticks (TM2.step (bootMachine d)) n (bootInput d raw) ⟨none,none,z⟩):
  Ticks (TM2.step (mainMachine d)) n (mainInput d raw) (afterBoot z):=by
  obtain ⟨s,hS,hP,hF⟩:=halt_to_next (mainBootLayout d) MainPhase.boot (fun _=>.size .seed)
    (bootMachine d) (mainMachine d) (fun _=>rfl) h
    (b:=mainInput d raw) ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];rfl⟩
  have hs:s=(afterBoot z).stk:=by
    funext k;cases k with
    | boot j=>have H:=congrFun hP j;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | _=>exact hF _ (by intro j e;cases e)
  rw [hs] at hS
  exact hS
end
end SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
