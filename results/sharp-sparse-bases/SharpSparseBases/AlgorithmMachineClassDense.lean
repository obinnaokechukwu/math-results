module
public import SharpSparseBases.AlgorithmMachineClassList
import Mathlib.Tactic
/-! Enumerate the actual singleton masks from physical unary axis sizes and
compute the complete dyadic class membership table on the actual residual.
The generator's reverse queue is consumed by the class scanner, giving
the forward rank order without an externally supplied mask or class table. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ClassDense
open Turing Turing.TM2to1 CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join)
open LocalOdometer (State initialState iterate capacity)
inductive Bank (K:ℕ) | gen (b:SingleMaskEnum.Bank K) | scan (b:ClassList.Bank)
deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | gen (p:SingleMaskEnum.Phase K) | scan (p:ClassList.Phase) | done
deriving DecidableEq, Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register

def genLayout (K:ℕ):Layout (@SingleMaskEnum.Alphabet K) (@Alphabet K):=
  ⟨⟨Bank.gen,fun _ _ h=>Bank.gen.inj h⟩,fun _=>Equiv.refl Bool⟩
def scanSlot {K:ℕ}:ClassList.Bank→Bank K
  | .queue=>.gen .queue | b=>.scan b
set_option linter.unusedTactic false in
def scanLayout (K:ℕ):Layout ClassList.Alphabet (@Alphabet K):=
  ⟨⟨scanSlot,by intro a b h;cases a <;> cases b <;> first | rfl | (cases h <;> rfl)⟩,fun _=>Equiv.refl Bool⟩
def machine {K:ℕ}:Phase K→Stmt K
  | .gen p=>relocate (genLayout K) Phase.gen (fun _=>.scan .next) (SingleMaskEnum.machine p)
  | .scan p=>relocate (scanLayout K) Phase.scan (fun _=>.done) (ClassList.machine p)
  | .done=>.halt
def owners {K:ℕ} (s:State K) (queue dense:List Bool) (static:TrialEvaluate.Field→List Bool) (target:ℕ):Bank K→List Bool
  | .gen b=>SingleMaskEnum.owners s [] queue b
  | .scan b=>ClassList.owners [] [] [] [] dense static [] target b
def cfg {K:ℕ} (p:Option (Phase K)) (v:Register) (s:State K) (queue dense:List Bool) (static:TrialEvaluate.Field→List Bool) (target:ℕ):Cfg K:=
  ⟨p,v,owners s queue dense static target⟩
theorem stack_calls {K:ℕ} (p:Phase K):stackCalls (machine p)≤4:=by
  cases p with
  | gen p=>rw [machine,relocate_calls];exact (SingleMaskEnum.stack_calls p).trans (by decide)
  | scan p=>rw [machine,relocate_calls];exact ClassList.stack_calls p
  | done=>simp [machine,stackCalls]
theorem liftExact {J P:Type} [DecidableEq J]
    {h:ℕ}
    (e:Layout (fun _:J=>Bool) (@Alphabet h)) (tag:P→Phase h) (finish:Register→Phase h)
    (child:P→TM2.Stmt (fun _:J=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:J=>Bool) P Register} {v:Register} {s:J→List Bool}
    (ht:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank h→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step (@machine h)) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code ht ha
  have H:t=b:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hb k
      have hmap:(t (e.slot k)).map (e.symbols k).symm=(b (e.slot k)).map (e.symbols k).symm:=e1.trans e2.symm
      have H:=congrArg (List.map (e.symbols k)) hmap
      simpa [List.map_map,Function.comp_def] using H
    · have hw:∀k,j≠e.slot k:=fun k hk=>hj ⟨k,hk⟩
      exact (hframe j hw).trans (hf j hw).symm
  rw [H] at ht
  exact ht

theorem genRun {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U:ℕ) (hU:∀i,r i≤U) (hK:0<K)
    (static:TrialEvaluate.Field→List Bool) (target:ℕ):
    let C:=capacity (initialState r)
    ∃n≤C*SingleMaskEnum.oneClock K U+1,Ticks (TM2.step machine) n
      (cfg (some (.gen (.mask (CellMask.firstPhase K)))) none (initialState r) [false] [] static target)
      (cfg (some (.scan .next)) (some true) (iterate (initialState r) C)
        (TrialList.queueWire (SingleMaskEnum.allMasks r).reverse) [] static target) := by
  intro C
  obtain ⟨n,hn,ht⟩:=SingleMaskEnum.encoded_all r hr U hU hK
  rw [SingleMaskEnum.collect_all] at ht
  refine ⟨n,hn,?_⟩
  apply liftExact (genLayout K) Phase.gen (fun _=>.scan .next) SingleMaskEnum.machine (fun _=>rfl) ht
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _ = _;rw [List.map_id];rfl
  · funext k;change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj;cases j with
    | gen b=>exact (hj b rfl).elim
    | scan b=>rfl

theorem scanRun {K:ℕ} (s:State K) (w L target:ℕ) (boxes:List (List Bool)) (residual:List Bool) (requests:List Recount.Request)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<L) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w) (hl:∀box∈boxes,box.length=L):
    let static:=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights L) requests residual
    ∃n≤boxes.length*ClassList.oneClock w L target requests residual+2,Ticks (TM2.step machine) n
      (cfg (some (.scan .next)) (some true) s (TrialList.queueWire boxes) [] static target)
      (cfg (some .done) (some false) s [] (ClassList.finalDense boxes residual requests target []) static target) := by
  intro static
  obtain ⟨n,hn,ht⟩:=ClassList.encoded_classes w L target boxes residual requests ha hres hw hc hl (some true)
  refine ⟨n,hn,?_⟩
  apply liftExact (scanLayout K) Phase.scan (fun _=>.done) ClassList.machine (fun _=>rfl) ht
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j with
    | gen b=>cases b <;> first | rfl | exact (hj .queue rfl).elim
    | scan b=>cases b <;> first | rfl | exact (hj .dense rfl).elim

def denseTable {K:ℕ} (r:Fin K→ℕ) (residual:List Bool) (requests:List Recount.Request) (target:ℕ):List Bool:=
  (SingleMaskEnum.allMasks r).map (fun box=>ClassList.classBit box residual requests target)

def clock (K U L C w target:ℕ) (requests:List Recount.Request) (residual:List Bool):ℕ:=
  C*SingleMaskEnum.oneClock K U+1+C*ClassList.oneClock w L target requests residual+3

theorem encoded_dense {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U w L target:ℕ) (hU:∀i,r i≤U) (hK:0<K)
    (residual:List Bool) (requests:List Recount.Request)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<L) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w) (hl:∀box∈SingleMaskEnum.allMasks r,box.length=L):
    let C:=capacity (initialState r)
    let static:=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights L) requests residual
    ∃n≤clock K U L C w target requests residual,Ticks (TM2.step machine) n
      (cfg (some (.gen (.mask (CellMask.firstPhase K)))) none (initialState r) [false] [] static target)
      (cfg none (some false) (iterate (initialState r) C) [] (denseTable r residual requests target) static target) := by
  intro C static
  obtain ⟨n,hn,h1⟩:=genRun r hr U hU hK static target
  obtain ⟨m,hm,h2⟩:=scanRun (iterate (initialState r) C) w L target (SingleMaskEnum.allMasks r).reverse residual requests ha hres hw hc (by simpa using hl)
  have hlen:(SingleMaskEnum.allMasks r).reverse.length=C:=by simp [SingleMaskEnum.allMasks,C]
  rw [hlen] at hm
  rw [ClassList.finalDense_eq,List.map_reverse,List.reverse_reverse,List.append_nil] at h2
  have h3:TM2.step machine (cfg (some .done) (some false) (iterate (initialState r) C) [] (denseTable r residual requests target) static target)=
    some (cfg none (some false) (iterate (initialState r) C) [] (denseTable r residual requests target) static target):=rfl
  refine ⟨n+m+1,?_,ticks_join (ticks_join h1 h2) (ConditionalTM2.ticks_one h3)⟩
  unfold clock
  change n≤C*SingleMaskEnum.oneClock K U+1 at hn
  omega

end SharpSparseBases.Algorithm.Binary.ClassDense
