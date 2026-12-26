module
public import SharpSparseBases.AlgorithmMachineGridChosenProjectionOwners
public import SharpSparseBases.AlgorithmMachineGridMiddleMaskTape
public import SharpSparseBases.AlgorithmMachineWeightedThresholdMasterTape
public import SharpSparseBases.AlgorithmMachineSampleGroupMeaning
import Mathlib.Tactic
/-! Shared physical owners for one selected multiplicity class and
grid length tuple. No derived table or chosen rank is present in a
second bank at entry. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroup
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
noncomputable section
inductive Bank (d a:ℕ)
 | grid (b:GridChosenProvision.Bank d a)
 | middle (b:GridMiddleMaskLoop.Bank d)
 | guardSaved
 | threshold (b:WeightedThresholdMaster.Bank)
 deriving DecidableEq
abbrev Alphabet {d a:ℕ} (_:Bank d a):=Bool
def gridLayout (d a:ℕ):Layout (GridChosenProvision.Alphabet (d:=d) (a:=a)) (Alphabet (d:=d) (a:=a)):=
  ⟨⟨Bank.grid,fun _ _ h=>Bank.grid.inj h⟩,fun _=>Equiv.refl Bool⟩
def rankOwner {d a:ℕ} (i:Fin d):Bank d a:=.grid (.inl (GridChosenProvision.rank i))
def sizeOwner {d a:ℕ} (i:Fin (d+2)):Bank d a:=.grid (.inl (GridChosenProvision.radial i))
def tableI {d a:ℕ}:Bank d a:=.grid (.inr (.grid (.grid (.projection .outI))))
def tableM {d a:ℕ}:Bank d a:=.grid (.inr (.grid (.perm .out)))
def tableY {d a:ℕ}:Bank d a:=.grid (.inr (.grid (.grid (.projection .outM))))
def countC {d a:ℕ}:Bank d a:=.grid (.inr (.prep .targets))
def middleSlot {d a:ℕ}:GridMiddleMaskLoop.Bank d→Bank d a
 | .rank i=>rankOwner i
 | .size i=>sizeOwner (GridChosenProvision.middleIndex i)
 | b=>.middle b
def middleBack {d a:ℕ}:Bank d a→GridMiddleMaskLoop.Bank d
 | .grid (.inl (.inl (.inr (.result i))))=>.rank i
 | .grid (.inl (.inl (.inl (.inl (.inl (.inl (.radix i)))))))=>
     match GridChosenProvision.middle i with | some j=>.size j | none=>.work
 | .middle b=>b
 | _=>.work
theorem middle_left {d a:ℕ}:Function.LeftInverse (middleBack (d:=d) (a:=a)) middleSlot:=by
  intro j
  cases j with
  | size i=>simp [middleSlot,sizeOwner,GridChosenProvision.radial,middleBack,GridChosenProvision.middle_middleIndex]
  | _=>rfl
def middleLayout (d a:ℕ):Layout (GridMiddleMaskLoop.Alphabet (d:=d)) (Alphabet (d:=d) (a:=a)):=
  ⟨⟨middleSlot,middle_left.injective⟩,fun _=>Equiv.refl Bool⟩
def guardSlot {d a:ℕ}:WordNonzero.Bank→Bank d a
 | .word=>tableI
 | .saved=>.guardSaved
def guardLayout (d a:ℕ):Layout WordNonzero.Alphabet (Alphabet (d:=d) (a:=a)):=
  ⟨⟨guardSlot,by intro x y h;cases x <;> cases y <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def thresholdSlot {d a:ℕ}:WeightedThresholdMaster.Bank→Bank d a
 | .cycle (.inl (.source i))=>
    if i=0 then sizeOwner 0
    else if i=2 then sizeOwner (Fin.last (d+1))
    else if i=4 then tableI else if i=5 then tableM else if i=6 then tableY
    else if i=7 then .middle .out else .threshold (.cycle (.inl (.source i)))
 | b=>.threshold b
def thresholdBack {d a:ℕ}:Bank d a→WeightedThresholdMaster.Bank
 | .grid (.inl (.inl (.inl (.inl (.inl (.inl (.radix i)))))))=>
   if i=0 then .cycle (.inl (.source 0)) else .cycle (.inl (.source 2))
 | .grid (.inr (.grid (.grid (.projection .outI))))=>.cycle (.inl (.source 4))
 | .grid (.inr (.grid (.perm .out)))=>.cycle (.inl (.source 5))
 | .grid (.inr (.grid (.grid (.projection .outM))))=>.cycle (.inl (.source 6))
 | .middle .out=>.cycle (.inl (.source 7))
 | .threshold b=>b
 | _=>.out
theorem threshold_left {d a:ℕ}:Function.LeftInverse (thresholdBack (d:=d) (a:=a)) thresholdSlot:=by
  intro j
  cases j with
  | cycle j=>cases j with
    | inl j=>cases j with
      | source i=>fin_cases i <;> simp [thresholdSlot,thresholdBack,sizeOwner,tableI,tableM,tableY,GridChosenProvision.radial]
      | _=>rfl
    | inr j=>rfl
  | _=>rfl
def thresholdLayout (d a:ℕ):Layout WeightedThresholdMaster.Alphabet (Alphabet (d:=d) (a:=a)):=
  ⟨⟨thresholdSlot,threshold_left.injective⟩,fun _=>Equiv.refl Bool⟩
inductive Phase (d a:ℕ)
 | grid (p:GridChosenProvision.Phase d a)
 | middle (p:GridMiddleMaskLoop.Phase d)
 | guard (p:WordNonzero.Phase)
 | decideGuard
 | reset
 | threshold (p:WeightedThresholdMaster.Phase)
 | done
abbrev Cfg d a:=TM2.Cfg (Alphabet (d:=d) (a:=a)) (Phase d a) (Option Bool)
abbrev Stmt d a:=TM2.Stmt (Alphabet (d:=d) (a:=a)) (Phase d a) (Option Bool)
noncomputable def machine (d a:ℕ) (ha:0<a):Phase d a→Stmt d a
 | .grid p=>relocate (gridLayout d a) .grid (fun _=>.middle (GridMiddleMaskLoop.phaseAt d d)) (GridChosenProvision.machine d a ha p)
 | .middle p=>relocate (middleLayout d a) .middle (fun _=>.guard (.scan false)) (GridMiddleMaskLoop.machine p)
 | .guard p=>relocate (guardLayout d a) .guard (fun _=>.decideGuard) (WordNonzero.machine p)
 | .decideGuard=>.branch (fun r=>r.getD false) (.goto fun _=>.reset) (.goto fun _=>.done)
 | .reset=>.load (fun _=>none) (.goto fun _=>.threshold (.triples .lNext))
 | .threshold p=>relocate (thresholdLayout d a) .threshold (fun _=>.done) (WeightedThresholdMaster.machine p)
 | .done=>.load (fun _=>none) .halt
def owners {d a:ℕ} (s:GridChosenProvision.Bank d a→List Bool) (ts:WeightedThresholdMaster.Bank→List Bool):Bank d a→List Bool
 | .grid b=>s b | .threshold b=>ts b | _=>[]
def input {d a:ℕ} (s:GridChosenProvision.Bank d a→List Bool) (C r g:ℕ) (out:List Bool):Cfg d a:=
  ⟨some (.grid (.choose (GridPrep.startPhase d a))),none,owners s (WeightedThresholdMaster.input 0 C 0 r g [] [] [] [] out).stk⟩
end
end SharpSparseBases.Algorithm.Binary.WeightedGroup
