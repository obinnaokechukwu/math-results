module
public import SharpSparseBases.AlgorithmMachineClassRawQuery
public import SharpSparseBases.AlgorithmMachineWeightedMaskFactorsClock
public import SharpSparseBases.AlgorithmMachineFiniteDrainInventory
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
namespace ClassRawFiniteInstances
noncomputable section
deriving instance Fintype for WeightScan.Phase
deriving instance Fintype for MaskCount.Phase
deriving instance Fintype for RecordEmit.Phase
deriving instance Fintype for CandidateBuild.Phase
deriving instance Fintype for TrialEvaluate.Phase
deriving instance Fintype for BestLoad.Phase
deriving instance Fintype for CellClassify.Phase
deriving instance Fintype for ClassList.Phase
deriving instance Fintype for CellMask.Phase
deriving instance Fintype for SingleMaskEnum.Phase
deriving instance Fintype for ClassDense.Phase
deriving instance Fintype for ClassRawQuery.Phase
end
end ClassRawFiniteInstances
namespace ClassRawQuery
open Turing StackLinker Turing.TM2to1 CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open ConditionalTM2 (Ticks)
open LocalOdometer (initialState capacity)
variable {h:ℕ}
theorem stack_calls (p:Phase h):stackCalls (machine p)≤4:=by
  cases p with
  | prep q=>rw [machine,relocate_calls];exact (ClassRawStatic.stack_calls q).trans (by decide)
  | copy i q=>rw [machine,relocate_calls];exact (CopyWord.stack_calls q).trans (by decide)
  | sentinel=>simp [machine,stackCalls]
  | run q=>rw [machine,relocate_calls];exact ClassDense.stack_calls q
  | done=>simp [machine,stackCalls]
private theorem stmt_support (q:Stmt h):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (h:ℕ):∃ S,TM1.Supports (tr (@machine h)) S:=by
  have H:TM2.Supports (@machine h) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ H⟩
def inputSize (U w target:ℕ) (requests:List Recount.Request) (residual:List Bool):ℕ:=
  U+w+target+(Recount.recountWire requests).length+residual.length
theorem input_bound (r:Fin h→ℕ) (U w target:ℕ) (hU:∀i,r i≤U) (requests:List Recount.Request) (residual:List Bool):
    Bounded (input r w target requests residual).stk (inputSize U w target requests residual):=by
  intro k;cases k with
  | axis i=>have H:=hU i;simp [input,owners,inputSize];omega
  | radix i=>have H:=hU i;simp [input,owners,inputSize];omega
  | unit=>simp [input,owners,inputSize,bits_length];omega
  | static f=>cases f <;> simp [input,owners,inputSize,bits_length] <;> omega
  | target=>simp [input,owners,inputSize,LevelMatch.tok];omega
  | _=>simp [input,owners,inputSize]
def price (r:Fin h→ℕ) (U w target:ℕ) (requests:List Recount.Request) (residual:List Bool):ℕ:=
  ClassRawStatic.price r w+copyPrice r 0+1+ClassDense.clock h U (List.ofFn r).sum
    (capacity (initialState r)) w target requests residual+1
def ordinaryClock (r:Fin h→ℕ) (U w target:ℕ) (requests:List Recount.Request) (residual:List Bool):ℕ:=
  let t:=price r U w target requests residual
  t*(1+4*(2*(inputSize U w target requests residual+4*t)+3))
theorem encoded_one_tape (r:Fin h→ℕ) (hr:∀i,0<r i) (U w target:ℕ) (hU:∀i,r i≤U) (hh:0<h)
    (requests:List Recount.Request) (residual:List Bool)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<(List.ofFn r).sum) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w):
    ∃ z:TapeCfg (Alphabet h) (Phase h) Register,∃ t≤ordinaryClock r U w target requests residual,∃ s,
      TrCfg (⟨none,some false,s⟩:Cfg h) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputSize U w target requests residual) (input r w target requests residual)) z ∧
      s (denseKey h)=ClassDense.denseTable r residual requests target ∧
      (∀ i,s (.radix i)=List.replicate (r i-1) false) ∧
      (∀i,s (.axis i)=List.replicate (r i) true) ∧
      (∀f,s (.static f)=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights (List.ofFn r).sum) requests residual f) ∧
      s .target=LevelMatch.tok target:=by
  obtain ⟨n,hn,s,hT,hD,hR,hA,hS,hTarget⟩:=encoded_query r hr U w target hU hh requests residual ha hres hw hc
  have hB:=input_bound r U w target hU requests residual
  obtain ⟨z,t,ht,hrel,hRun⟩:=translate_run machine hT (packedTape_related _ _ hB) _ 4 hB stack_calls
  refine ⟨z,t,ht.trans ?_,s,hrel,hRun,hD,hR,hA,hS,hTarget⟩
  change n≤price r U w target requests residual at hn
  dsimp [ordinaryClock]
  rw [Nat.mul_comm n 4]
  gcongr
/-- After the class table has been used, retire local class scratch by
real finite-bank pops, including the class-only D and zero-cost wire.
Preserve actual input source owners and current residual/target. -/
def keep :Bank h→Bool
  | .axis _ | .radix _ | .unit | .target=>true
  | .static .weights | .static .D=>false
  | .static _=>true
  | _=>false
theorem rearm_after (a b:Cfg h) (t L:ℕ) (hr:Ticks (TM2.step machine) t a b)
    (hL:Bounded a.stk L):
    let slots:=FiniteDrain.scratchSlots (keep (h:=h))
    ∃ n≤Fintype.card (Bank h)*(L+t*4+1)+1,∃ z,
      Ticks (TM2.step (FiniteDrain.machine slots)) n
        (FiniteDrain.cfg (some (FiniteDrain.start (Fintype.card (FiniteDrain.Scratch (keep (h:=h)))))) b.var b.stk) z ∧
      z.l=none ∧ z.var=none ∧ ∀k,z.stk k=if keep k then b.stk k else []:=by
  exact FiniteDrain.actual_clear_after keep machine a b t L 4 hr hL stack_calls
end ClassRawQuery
end SharpSparseBases.Algorithm.Binary
