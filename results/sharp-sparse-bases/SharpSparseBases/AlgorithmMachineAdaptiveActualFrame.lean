module
public import SharpSparseBases.AlgorithmMachineAdaptiveActualAuxiliary
public import SharpSparseBases.AlgorithmMachineAdaptiveFamilyFinite
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open AdaptiveRationalHost
/-- One fixed finite bank alphabet for every input with the same arity.
Different source submachines have distinct owners by construction. -/
abbrev ActualFrame (d:ℕ):Type:=
    (ClassRawQuery.Bank (d+2) ⊕ SingletonGenerator.Bank (d+2)) ⊕
      ((PivotRawPrepared.Bank d ⊕ SampleBank d) ⊕ Bool)
noncomputable instance actualFrameDecEq (d:ℕ):DecidableEq (ActualFrame d):=inferInstanceAs (DecidableEq
  ((ClassRawQuery.Bank (d+2) ⊕ SingletonGenerator.Bank (d+2)) ⊕ ((PivotRawPrepared.Bank d ⊕ SampleBank d) ⊕ Bool)))
noncomputable instance actualHostDecEq (d:ℕ):DecidableEq (AdaptiveRationalHost.Bank d (ActualFrame d)):=by
  letI : DecidableEq (DynamicLoop.Bank ⊕ ActualFrame d):=inferInstance
  infer_instance
noncomputable instance actualAuxDecEq (d:ℕ):DecidableEq (AuxiliaryIngress.Bank (d:=d) (X:=ActualFrame d)):=inferInstance
def actualClass (d:ℕ):ClassRawQuery.Bank (d+2)↪ActualFrame d:=
  ⟨fun k=>.inl (.inl k),fun _ _ h=>Sum.inl.inj (Sum.inl.inj h)⟩
def actualSingle (d:ℕ):SingletonGenerator.Bank (d+2)↪ActualFrame d:=
  ⟨fun k=>.inl (.inr k),fun _ _ h=>Sum.inr.inj (Sum.inl.inj h)⟩
def actualPivot (d:ℕ):PivotRawPrepared.Bank d↪ActualFrame d:=
  ⟨fun k=>.inr (.inl (.inl k)),fun _ _ h=>Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))⟩
def actualSample (d:ℕ):SampleBank d↪ActualFrame d:=
  ⟨fun k=>.inr (.inl (.inr k)),fun _ _ h=>Sum.inr.inj (Sum.inl.inj (Sum.inr.inj h))⟩
def actualSave (d:ℕ):ActualFrame d:=.inr (.inr false)
def actualRev (d:ℕ):ActualFrame d:=.inr (.inr true)
theorem actualClass_disjoint (d:ℕ) (a b):actualClass d a≠actualSingle d b:=by intro h;cases h
theorem actualPivot_disjoint (d:ℕ) (k):actualPivot d k≠actualSingle d (.scan .out):=by intro h;cases h
theorem actualSample_disjoint (d:ℕ) (k):actualSample d k≠actualSingle d (.scan .out):=by intro h;cases h
theorem actualSample_pivot (d:ℕ) (k):actualSample d k≠actualPivot d (PivotRawPrepared.outKey d):=by intro h;cases h
theorem actual_single_rev (d:ℕ):actualSingle d (.scan .out)≠actualRev d:=by intro h;cases h
theorem actual_pivot_rev (d:ℕ):actualPivot d (PivotRawPrepared.outKey d)≠actualRev d:=by intro h;cases h
theorem actual_single_save (d:ℕ):actualSingle d (.scan .out)≠actualSave d:=by intro h;cases h
theorem actual_pivot_save (d:ℕ):actualPivot d (PivotRawPrepared.outKey d)≠actualSave d:=by intro h;cases h
noncomputable def actualGenerator (d:ℕ) (side:Bool):Phase d (PivotPhase d) (SamplePhase d)→
    TM2.Stmt (AdaptiveRationalHost.Alphabet d (ActualFrame d)) (Phase d (PivotPhase d) (SamplePhase d)) (Option Bool):=
  machine (actualClass d) (actualSingle d) (actualClass_disjoint d) (actualPivot d (PivotRawPrepared.outKey d)) (actualRev d)
    (actualPivot_disjoint d _).symm (actual_single_rev d) (actual_pivot_rev d) side
    (pivotMachine (actualPivot d) side) (sampleMachine (actualSample d) side) (pivotStart d) (sampleStart d)
noncomputable def actualMachine (d:ℕ):AdaptiveRationalHost.Phase d (Phase d (PivotPhase d) (SamplePhase d))→
    TM2.Stmt (AdaptiveRationalHost.Alphabet d (ActualFrame d)) (AdaptiveRationalHost.Phase d (Phase d (PivotPhase d) (SamplePhase d))) (Option Bool):=
  AdaptiveRationalHost.machine (actualSave d) (actualGenerator d) (fun _=>start)
set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem actual_finite_support (d:ℕ):∃S,TM1.Supports (tr (actualMachine d)) S:=
  AdaptiveRationalHost.finite_support (actualSave d) (actualGenerator d) (fun _=>start)
noncomputable def actualAuxiliaryMachine (d:ℕ):AuxiliaryIngress.Phase d (Phase d (PivotPhase d) (SamplePhase d))→
    TM2.Stmt (AuxiliaryIngress.Alphabet (d:=d) (X:=ActualFrame d)) (AuxiliaryIngress.Phase d (Phase d (PivotPhase d) (SamplePhase d))) (Option Bool):=
  AuxiliaryIngress.machine (actualSave d) (actualGenerator d) (fun _=>start)
set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem actual_auxiliary_finite_support (d:ℕ):∃S,TM1.Supports (tr (actualAuxiliaryMachine d)) S:=
  AuxiliaryIngress.finite_support (actualSave d) (actualGenerator d) (fun _=>start)
end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
