module
public import SharpSparseBases.AlgorithmMachineRawSingletonSource
public import SharpSparseBases.AlgorithmMachineCandidateQueueAppend
public import SharpSparseBases.AlgorithmMachineClassRawTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
namespace SingletonFiniteInstances
noncomputable section
deriving instance Fintype for ReverseFieldQueue.Phase
deriving instance Fintype for SingletonPositive.Phase
deriving instance Fintype for SingletonGenerator.Phase
deriving instance Fintype for RawSingleton.Phase
end
end SingletonFiniteInstances
namespace SingletonTape
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
theorem stmt_support {B P:Type} [Fintype P] (q:TM2.Stmt (fun _:B=>Bool) P (Option Bool)):
    TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support {B P:Type} [Fintype B] [DecidableEq B] [Fintype P] [Inhabited P]
    (M:P→TM2.Stmt (fun _:B=>Bool) P (Option Bool)):∃S,TM1.Supports (tr M) S:=by
  have h:TM2.Supports M Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def ordinaryClock (L t k:ℕ):ℕ:=t*(1+k*(2*(L+k*t)+3))
theorem translated {B P:Type} [Fintype B] [DecidableEq B] [Fintype P] [Inhabited P]
    (M:P→TM2.Stmt (fun _:B=>Bool) P (Option Bool)) (a b:TM2.Cfg (fun _:B=>Bool) P (Option Bool))
    (L t T k:ℕ) (hL:Bounded a.stk L) (ht:t≤T) (hc:∀p,stackCalls (M p)≤k)
    (h:Ticks (TM2.step M) t a b):
    ∃z:TapeCfg (fun _:B=>Bool) P (Option Bool),∃n≤ordinaryClock L T k,
      TrCfg b z ∧ Ticks (TM1.step (tr M)) n (packedTape L a) z:=by
  obtain ⟨z,n,hn,hrel,hRun⟩:=translate_run M h (packedTape_related _ _ hL) _ k hL hc
  refine ⟨z,n,hn.trans ?_,hrel,hRun⟩
  unfold ordinaryClock
  rw [Nat.mul_comm t k]
  gcongr
end SingletonTape

namespace RawSingleton
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
variable {h:ℕ}
theorem finite_support (h:ℕ):∃S,TM1.Supports (tr (@machine h)) S:=SingletonTape.finite_support _
def inputSize (U w:ℕ) (req:List Recount.Request) (residual:List Bool):ℕ:=
  ClassRawQuery.inputSize U w 0 req residual
theorem input_bound (r:Fin h→ℕ) (U w:ℕ) (hU:∀i,r i≤U) (req:List Recount.Request) (residual:List Bool):
    Bounded (input r w req residual).stk (inputSize U w req residual):=by
  intro k;cases k with
  | gen k=>simp [input]
  | raw k=>
    have H:=ClassRawQuery.input_bound r U w 0 hU req residual k
    by_cases he:k=.target
    · subst k;simp [input,ClassRawPrefix.input]
    · simpa [input,ClassRawPrefix.input,ClassRawQuery.input,inputSize,Function.update_of_ne he] using H
theorem encoded_one_tape (r:Fin h→ℕ) (hr:∀i,0<r i) (U w:ℕ) (hU:∀i,r i≤U) (hh:0<h)
    (requests:List Recount.Request) (residual:List Bool)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<(List.ofFn r).sum) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w):
    let out:=TrialList.queueWire ((SingleMaskEnum.allMasks r).filter
      (fun word=>SingletonPositive.positive word residual requests)).reverse
    ∃z:TapeCfg (Alphabet h) (Phase h) Register,∃n≤SingletonTape.ordinaryClock (inputSize U w requests residual) (clock r U w requests residual) 4,∃s,
      TrCfg (⟨none,some false,s⟩:Cfg h) z ∧
      Ticks (TM1.step (tr machine)) n (packedTape (inputSize U w requests residual) (input r w requests residual)) z ∧
      s (queueKey h)=out ∧
      (∀i,s (.raw (.axis i))=List.replicate (r i) true) ∧
      (∀i,s (.raw (.radix i))=List.replicate (r i-1) false) ∧
      s (.raw .unit)=bits w 1 ∧
      (∀f,s (.raw (.static f))=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights (List.ofFn r).sum) requests residual f):=by
  intro out
  obtain ⟨n,hn,s,hRun,ho,hax,hrad,hu,hstatic,_,_⟩:=encoded r hr U w hU hh requests residual ha hres hw hc
  obtain ⟨z,t,ht,hrel,htrace⟩:=SingletonTape.translated machine _ _ _ n _ 4
    (input_bound r U w hU requests residual) hn stack_calls hRun
  exact ⟨z,t,ht,s,hrel,htrace,ho,hax,hrad,hu,hstatic⟩
def keep :Bank h→Bool
  | .raw (.axis _) | .raw (.radix _) | .raw .unit=>true
  | .raw (.static .D) | .raw (.static .weights)=>false
  | .raw (.static _)=>true
  | .gen (.scan .out)=>true
  | _=>false
theorem rearm_after (a b:Cfg h) (t L:ℕ) (hr:Ticks (TM2.step machine) t a b)
    (hL:Bounded a.stk L):
    let slots:=FiniteDrain.scratchSlots (keep (h:=h))
    ∃n≤Fintype.card (Bank h)*(L+t*4+1)+1,∃z,
      Ticks (TM2.step (FiniteDrain.machine slots)) n
        (FiniteDrain.cfg (some (FiniteDrain.start (Fintype.card (FiniteDrain.Scratch (keep (h:=h)))))) b.var b.stk) z ∧
      z.l=none ∧ z.var=none ∧ ∀k,z.stk k=if keep k then b.stk k else []:=by
  exact FiniteDrain.actual_clear_after keep machine a b t L 4 hr hL stack_calls
end RawSingleton
end SharpSparseBases.Algorithm.Binary
