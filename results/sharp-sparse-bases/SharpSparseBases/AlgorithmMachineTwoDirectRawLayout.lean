module
public import SharpSparseBases.AlgorithmMachineTwoOriginalPivotWidthTape
public import SharpSparseBases.AlgorithmMachineTwoDirectPreparedOuter
public import SharpSparseBases.AlgorithmMachineTwoDirectScratchSeedData

/-! Shared owner layout for the final raw direct controller.
The protected raw owners are not copied into a separate oracle frame;
they are actual aliases of outer host banks. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRawLayout
open Turing StackLinker CountedStackCompiler
open TwoDirectPreparedOuter (H D)
noncomputable section
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 5000000
local instance hEq:DecidableEq H:=TwoDirectRoundHost.bankEq
local instance hFinite:Fintype H:=TwoDirectOuter.hFinite
abbrev R:=TwoOriginalPivotWidth.Bank
abbrev SeedBank:=FiniteFanout.Bank H 7
abbrev OuterBank:=TwoDirectPreparedOuter.Bank
inductive Bank | raw (k:R) | host (j:H) | seedSrc (i:Fin 7) | seedWork
  | template (i:Fin D) | templateWork | checkSaved
  deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
def rawLayout:Layout TwoOriginalPivotWidth.Alphabet Alphabet:=
  ⟨⟨Bank.raw,fun _ _ h=>Bank.raw.inj h⟩,fun _=>Equiv.refl Bool⟩
def xKey:R:=.ready TwoOriginalReady.xKey
def wKey:R:=TwoOriginalPivotWidth.pivotKey
def fuelKey:R:=.ready (.setup (.seed .fuel))
def rowKey:R:=.ready (.setup (.seed .row))
def colKey:R:=.ready (.setup (.seed .col))
def reserved (k:R):Prop:=k=xKey ∨ k=wKey ∨ k=fuelKey ∨ k=rowKey ∨ k=colKey
def hostSlot (dr:H→Option R) (j:H):Bank:=match dr j with | some k=>.raw k | none=>.host j
theorem host_inj (dr:H→Option R) (hd:∀i j k,dr i=some k→dr j=some k→i=j):
    Function.Injective (hostSlot dr):=by
  intro i j h
  cases hi:dr i <;> cases hj:dr j <;> simp [hostSlot,hi,hj] at h
  · exact h
  · subst_vars;exact hd _ _ _ hi hj
theorem host_disjoint (dr:H→Option R) (hd:∀ j k,dr j=some k→¬reserved k) (j:H) (k:R) (hk:reserved k):
    hostSlot dr j≠.raw k:=by
  intro h
  cases hh:dr j <;> simp [hostSlot,hh] at h
  subst_vars;exact hd _ _ hh hk
def seedSlot (dr:H→Option R):SeedBank→Bank
  | .child j=>hostSlot dr j
  | .source i=>if i=0 then .raw xKey else if i=1 then .raw wKey else .seedSrc i
  | .work=>.seedWork
theorem src_inj:Function.Injective (fun i:Fin 7=>seedSlot (fun _=>none) (.source i)):=by
  intro i j h;fin_cases i <;> fin_cases j <;> first | rfl | cases h
theorem seed_inj (dr:H→Option R) (hd:∀i j k,dr i=some k→dr j=some k→i=j)
    (hr:∀ j k,dr j=some k→¬reserved k):Function.Injective (seedSlot dr):=by
  intro i j h
  cases i with
  | child i=>cases j with
    | child j=>exact congrArg FiniteFanout.Bank.child (host_inj dr hd h)
    | source j=>
      fin_cases j <;> first
        | exact False.elim (host_disjoint dr hr i _ (by simp [reserved]) h)
        | (cases hh:dr i <;> simp [seedSlot,hostSlot,hh] at h)
    | work=>cases hh:dr i <;> simp [seedSlot,hostSlot,hh] at h
  | source i=>cases j with
    | child j=>
      fin_cases i <;> first
        | exact False.elim (host_disjoint dr hr j _ (by simp [reserved]) h.symm)
        | (cases hh:dr j <;> simp [seedSlot,hostSlot,hh] at h)
    | source j=>exact congrArg FiniteFanout.Bank.source (src_inj h)
    | work=>fin_cases i <;> cases h
  | work=>cases j with
    | child j=>cases hh:dr j <;> simp [seedSlot,hostSlot,hh] at h
    | source j=>fin_cases j <;> cases h
    | work=>rfl
def seedLayout (dr:H→Option R) (hd:∀i j k,dr i=some k→dr j=some k→i=j)
    (hr:∀ j k,dr j=some k→¬reserved k):Layout (@FiniteFanout.Alphabet H 7) Alphabet:=
  ⟨⟨seedSlot dr,seed_inj dr hd hr⟩,fun _=>Equiv.refl Bool⟩
def outerSlot (dr:H→Option R):OuterBank→Bank
  | .frame (.child j)=>hostSlot dr j
  | .frame (.source i)=>.template i
  | .frame .work=>.templateWork
  | .fuel=>.raw fuelKey
  | .terminalRow=>.raw rowKey
  | .terminalCol=>.raw colKey
  | .checkSaved=>.checkSaved
theorem outer_inj (dr:H→Option R) (hd:∀i j k,dr i=some k→dr j=some k→i=j)
    (hr:∀ j k,dr j=some k→¬reserved k):Function.Injective (outerSlot dr):=by
  intro i j h
  cases i with
  | frame i=>
    cases i with
    | child i=>cases j with
      | frame j=>cases j with
        | child j=>exact congrArg (fun j=>TwoDirectOuter.Bank.frame (.child j)) (host_inj dr hd h)
        | _=>cases hh:dr i <;> simp [outerSlot,hostSlot,hh] at h
      | fuel=>exact False.elim (host_disjoint dr hr i _ (by simp [reserved]) h)
      | terminalRow=>exact False.elim (host_disjoint dr hr i _ (by simp [reserved]) h)
      | terminalCol=>exact False.elim (host_disjoint dr hr i _ (by simp [reserved]) h)
      | checkSaved=>cases hh:dr i <;> simp [outerSlot,hostSlot,hh] at h
    | source i=>cases j with
      | frame j=>cases j with
        | child j=>cases hh:dr j <;> simp [outerSlot,hostSlot,hh] at h
        | source j=>cases h;rfl
        | work=>cases h
      | _=>cases h
    | work=>cases j with
      | frame j=>cases j with
        | child j=>cases hh:dr j <;> simp [outerSlot,hostSlot,hh] at h
        | _=>first | rfl | cases h
      | _=>cases h
  | fuel=>cases j with
    | frame j=>cases j with
      | child j=>exact False.elim (host_disjoint dr hr j _ (by simp [reserved]) h.symm)
      | _=>cases h
    | _=>first | rfl | cases h
  | terminalRow=>cases j with
    | frame j=>cases j with
      | child j=>exact False.elim (host_disjoint dr hr j _ (by simp [reserved]) h.symm)
      | _=>cases h
    | _=>first | rfl | cases h
  | terminalCol=>cases j with
    | frame j=>cases j with
      | child j=>exact False.elim (host_disjoint dr hr j _ (by simp [reserved]) h.symm)
      | _=>cases h
    | _=>first | rfl | cases h
  | checkSaved=>cases j with
    | frame j=>cases j with
      | child j=>cases hh:dr j <;> simp [outerSlot,hostSlot,hh] at h
      | _=>cases h
    | _=>first | rfl | cases h
def outerLayout (dr:H→Option R) (hd:∀i j k,dr i=some k→dr j=some k→i=j)
    (hr:∀ j k,dr j=some k→¬reserved k):Layout TwoDirectPreparedOuter.Alphabet Alphabet:=
  ⟨⟨outerSlot dr,outer_inj dr hd hr⟩,fun _=>Equiv.refl Bool⟩
end
end SharpSparseBases.Algorithm.Binary.TwoDirectRawLayout
