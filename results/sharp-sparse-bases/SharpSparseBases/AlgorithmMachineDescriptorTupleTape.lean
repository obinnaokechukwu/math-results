module
public import SharpSparseBases.AlgorithmMachineDescriptorTupleUniform
public import SharpSparseBases.AlgorithmMachineDescriptorTupleLoop
import Mathlib.Tactic

/-! Finite control and actual ordinary TM1 lowering of the repeated
source descriptor tuple controller. The source exact cycle witnesses
must still be instantiated; not a whole original-input theorem. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
namespace DescriptorJob
deriving instance Fintype for Phase
end DescriptorJob
namespace DescriptorRetire
deriving instance Fintype for Phase
end DescriptorRetire
namespace DescriptorEmitJob
deriving instance Fintype for Phase
end DescriptorEmitJob
namespace DescriptorTupleLoad
deriving instance Fintype for Phase
end DescriptorTupleLoad
namespace DescriptorTupleEmit
deriving instance Fintype for Phase
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
end DescriptorTupleEmit
namespace DescriptorTupleLoop
deriving instance Fintype for Phase
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
end DescriptorTupleLoop

namespace DescriptorTupleLoad
theorem stack_calls {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank) (p:Phase K):
    stackCalls (machine rank hinj p)≤2:=by
  cases p with
  | read p=>rw [machine,relocate_calls];exact UnaryTupleRead.stack_calls p
  | ready=>simp [machine,stackCalls]
end DescriptorTupleLoad

namespace DescriptorTupleEmit
theorem stack_calls {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank) (mode:TokenTagStream.Mode) (sgn:Bool) (p:Phase K):
    stackCalls (machine rank hinj mode sgn p)≤6:=by
  cases p with
  | load p=>rw [machine,relocate_calls];exact (DescriptorTupleLoad.stack_calls rank hinj p).trans (by decide)
  | emit p=>rw [machine,relocate_calls];exact DescriptorEmitJob.stack_calls mode sgn p
  | clear p=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls (clearSlots rank) p).trans (by decide)
  | _=>simp [machine,stackCalls]
end DescriptorTupleEmit

namespace DescriptorTupleLoop
set_option maxRecDepth 4096
theorem stack_calls {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank) (mode:TokenTagStream.Mode) (sgn:Bool) (p:Phase K):
    stackCalls (machine rank hinj mode sgn p)≤6:=by
  cases p with
  | cycle p=>rw [machine,relocate_calls];exact DescriptorTupleEmit.stack_calls rank hinj mode sgn p
  | _=>simp [machine,stackCalls]
private theorem support_stmt {K:ℕ} (p:Stmt K):TM2.SupportsStmt Finset.univ p:=by
  induction p with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank) (mode:TokenTagStream.Mode) (sgn:Bool):
    ∃ S,TM1.Supports (tr (machine rank hinj mode sgn)) S:=by
  have h:TM2.Supports (machine rank hinj mode sgn) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>support_stmt _⟩
  exact ⟨_,tr_supports (machine rank hinj mode sgn) h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+6*(2*(L+T*6)+3))
theorem ordinary {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank) (mode:TokenTagStream.Mode) (sgn:Bool)
    (a b:Cfg K) (L T:ℕ) (hL:Bounded a.stk L)
    (h:∃ n≤T,Ticks (TM2.step (machine rank hinj mode sgn)) n a b):
    ∃ z:TapeCfg Alphabet (Phase K) Register,∃ t≤tapeClock L T,
      TrCfg b z ∧ Ticks (TM1.step (tr (machine rank hinj mode sgn))) t (packedTape L a) z:=by
  obtain ⟨n,hn,h⟩:=h
  obtain ⟨z,t,ht,hr,he⟩:=translate_run (machine rank hinj mode sgn) h (packedTape_related L a hL) L 6 hL (stack_calls rank hinj mode sgn)
  refine ⟨z,t,ht.trans ?_,hr,he⟩
  unfold tapeClock
  gcongr
end DescriptorTupleLoop
end SharpSparseBases.Algorithm.Binary
