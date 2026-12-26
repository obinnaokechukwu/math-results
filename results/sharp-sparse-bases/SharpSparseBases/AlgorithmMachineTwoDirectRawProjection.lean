module
public import SharpSparseBases.AlgorithmMachineTwoDirectRawLayout

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRawLayout
open Turing StackLinker CountedStackCompiler
open TwoDirectPreparedOuter (H D)
noncomputable section
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
local instance projHEq:DecidableEq H:=TwoDirectRoundHost.bankEq
local instance projHFinite:Fintype H:=TwoDirectOuter.hFinite
def rawOwners (s:R→List Bool):Bank→List Bool
  | .raw j=>s j
  | _=>[]
def preHost (dr:H→Option R) (s:R→List Bool) (j:H):List Bool:=
  match dr j with | some k=>s k | none=>[]
theorem init_host (dr:H→Option R) (s:R→List Bool) (j:H):
    rawOwners s (hostSlot dr j)=preHost dr s j:=by cases h:dr j <;> simp [hostSlot,preHost,rawOwners,h]
def preSeed (s:R→List Bool):Fin 7→List Bool:=![s xKey,s wKey,[],[],[],[],[]]
theorem init_seed (dr:H→Option R) (s:R→List Bool) (j:SeedBank):
    rawOwners s (seedSlot dr j)=FiniteFanout.owners (preHost dr s) (preSeed s) j:=by
  cases j with
  | child j=>exact init_host dr s j
  | source i=>fin_cases i <;> rfl
  | work=>rfl
theorem seed_raw_frame (dr:H→Option R) (hr:∀ j k,dr j=some k→¬reserved k)
    (k:R) (hk:k=fuelKey ∨ k=rowKey ∨ k=colKey):
    ∀ j, Bank.raw k≠seedSlot dr j:=by
  intro j
  cases j with
  | child j=>exact (host_disjoint dr hr j k (by rcases hk with h|h|h <;> subst k <;> simp [reserved])).symm
  | source i=>rcases hk with h|h|h <;> subst k <;> fin_cases i <;> intro e <;> cases e
  | work=>intro e;cases e
theorem seed_template_frame (dr:H→Option R) (i:Fin D):∀ j,Bank.template i≠seedSlot dr j:=by
  intro j
  cases j with
  | child j=>cases h:dr j <;> simp [seedSlot,hostSlot,h]
  | source j=>fin_cases j <;> intro e <;> cases e
  | work=>intro e;cases e
theorem seed_work_frame (dr:H→Option R):∀ j,Bank.templateWork≠seedSlot dr j:=by
  intro j
  cases j with
  | child j=>cases h:dr j <;> simp [seedSlot,hostSlot,h]
  | source j=>fin_cases j <;> intro e <;> cases e
  | work=>intro e;cases e
theorem seed_check_frame (dr:H→Option R):∀ j,Bank.checkSaved≠seedSlot dr j:=by
  intro j
  cases j with
  | child j=>cases h:dr j <;> simp [seedSlot,hostSlot,h]
  | source j=>fin_cases j <;> intro e <;> cases e
  | work=>intro e;cases e
end
end SharpSparseBases.Algorithm.Binary.TwoDirectRawLayout
