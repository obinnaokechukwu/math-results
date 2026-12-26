module
public import SharpSparseBases.AlgorithmMachineSingletonSourceOrder
import Mathlib.Tactic
/-! Physical source singleton candidate generator: mixed-radix enumeration,
record reversal and positive mask filter, so the result is the exact
reversed source candidate order, with residue and incidence preserved. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SingletonGenerator
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open LocalOdometer (State initialState iterate capacity)
inductive Bank (K:ℕ) | gen (b:SingleMaskEnum.Bank K) | rev (b:ReverseFieldQueue.Bank)
  | scan (b:SingletonPositive.Bank) deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | gen (p:SingleMaskEnum.Phase K) | revStart | rev (p:ReverseFieldQueue.Phase)
  | scanStart | scan (p:SingletonPositive.Phase) | done deriving DecidableEq,Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def genLayout (K:ℕ):Layout (@SingleMaskEnum.Alphabet K) (@Alphabet K):=
  ⟨⟨Bank.gen,fun _ _ h=>Bank.gen.inj h⟩,fun _=>Equiv.refl Bool⟩
def revSlot {K:ℕ}:ReverseFieldQueue.Bank→Bank K
  | .input=>.gen .queue | b=>.rev b
def revLayout (K:ℕ):Layout ReverseFieldQueue.Alphabet (@Alphabet K):=
  ⟨⟨revSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def scanSlot {K:ℕ}:SingletonPositive.Bank→Bank K
  | .input=>.rev .out | b=>.scan b
set_option linter.unusedTactic false in
def scanLayout (K:ℕ):Layout SingletonPositive.Alphabet (@Alphabet K):=
  ⟨⟨scanSlot,by intro a b h;cases a <;> cases b <;> first | rfl | (cases h <;> rfl)⟩,fun _=>Equiv.refl Bool⟩
def machine {K:ℕ}:Phase K→Stmt K
  | .gen p=>relocate (genLayout K) Phase.gen (fun _=>.revStart) (SingleMaskEnum.machine p)
  | .revStart=>.load (fun _=>none) (.goto fun _=>.rev .next)
  | .rev p=>relocate (revLayout K) Phase.rev (fun _=>.scanStart) (ReverseFieldQueue.machine p)
  | .scanStart=>.load (fun _=>none) (.goto fun _=>.scan .next)
  | .scan p=>relocate (scanLayout K) Phase.scan (fun _=>.done) (SingletonPositive.machine p)
  | .done=>.halt
def owners {K:ℕ} (s:State K) (queue forward out:List Bool) (static:TrialEvaluate.Field→List Bool):Bank K→List Bool
  | .gen b=>SingleMaskEnum.owners s [] queue b
  | .rev b=>ReverseFieldQueue.owners [] [] forward b
  | .scan b=>SingletonPositive.owners [] [] [] [] [] out static b
def cfg {K:ℕ} (p:Option (Phase K)) (v:Register) (s:State K) (queue forward out:List Bool) (static:TrialEvaluate.Field→List Bool):Cfg K:=
  ⟨p,v,owners s queue forward out static⟩
theorem stack_calls {K:ℕ} (p:Phase K):stackCalls (machine p)≤4:=by
  cases p with
  | gen p=>rw [machine,relocate_calls];exact (SingleMaskEnum.stack_calls p).trans (by decide)
  | rev p=>rw [machine,relocate_calls];exact (ReverseFieldQueue.stack_calls p).trans (by decide)
  | scan p=>rw [machine,relocate_calls];exact SingletonPositive.stack_calls p
  | _=>simp [machine,stackCalls]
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
    (static:TrialEvaluate.Field→List Bool):
    let C:=capacity (initialState r)
    ∃n≤C*SingleMaskEnum.oneClock K U+1,Ticks (TM2.step machine) n
      (cfg (some (.gen (.mask (CellMask.firstPhase K)))) none (initialState r) [false] [false] [false] static)
      (cfg (some .revStart) (some true) (iterate (initialState r) C)
        (TrialList.queueWire (SingleMaskEnum.allMasks r).reverse) [false] [false] static):=by
  intro C
  obtain ⟨n,hn,ht⟩:=SingleMaskEnum.encoded_all r hr U hU hK
  rw [SingleMaskEnum.collect_all] at ht
  refine ⟨n,hn,?_⟩
  apply liftExact (genLayout K) Phase.gen (fun _=>.revStart) SingleMaskEnum.machine (fun _=>rfl) ht
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _ = _;rw [List.map_id];rfl
  · funext k;change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj;cases j with
    | gen b=>exact (hj b rfl).elim
    | _=>rfl

theorem revRun {K:ℕ} (s:State K) (xs:List (List Bool)) (static:TrialEvaluate.Field→List Bool):
    Ticks (TM2.step machine) ((xs.map (fun x=>7*x.length+11)).sum+3)
      (cfg (some .revStart) (some true) s (TrialList.queueWire xs) [false] [false] static)
      (cfg (some .scanStart) (some false) s [] (TrialList.queueWire xs.reverse) [false] static):=by
  have h1:TM2.step machine (cfg (some .revStart) (some true) s (TrialList.queueWire xs) [false] [false] static)=
    some (cfg (some (.rev .next)) none s (TrialList.queueWire xs) [false] [false] static):=rfl
  have h2:Ticks (TM2.step machine) ((xs.map (fun x=>7*x.length+11)).sum+2)
      (cfg (some (.rev .next)) none s (TrialList.queueWire xs) [false] [false] static)
      (cfg (some .scanStart) (some false) s [] (TrialList.queueWire xs.reverse) [false] static):=by
    apply liftExact (revLayout K) Phase.rev (fun _=>.scanStart) ReverseFieldQueue.machine (fun _=>rfl)
      (ReverseFieldQueue.encoded_reverse xs)
    · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
    · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
    · intro j hj;cases j with
      | gen b=>cases b <;> first | rfl | exact (hj .input rfl).elim
      | rev b=>cases b <;> first | rfl | exact (hj .out rfl).elim
      | scan b=>rfl
  convert ticks_join (ticks_one h1) h2 using 1
  omega

theorem scanRun {K:ℕ} (s:State K) (w L:ℕ) (xs:List (List Bool)) (residual:List Bool) (requests:List Recount.Request)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<L) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w) (hl:∀box∈xs,box.length=L):
    let static:=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights L) requests residual
    ∃n≤xs.length*SingletonPositive.price w L requests residual+3,Ticks (TM2.step machine) n
      (cfg (some .scanStart) (some false) s [] (TrialList.queueWire xs) [false] static)
      (cfg (some .done) (some false) s [] []
        (TrialList.queueWire (xs.filter (fun word=>SingletonPositive.positive word residual requests)).reverse) static):=by
  intro static
  have h1:TM2.step machine (cfg (some .scanStart) (some false) s [] (TrialList.queueWire xs) [false] static)=
    some (cfg (some (.scan .next)) none s [] (TrialList.queueWire xs) [false] static):=rfl
  obtain ⟨n,hn,ht⟩:=SingletonPositive.encoded_filter w L xs residual requests hl ha hres hw hc
  have h2:Ticks (TM2.step machine) n
      (cfg (some (.scan .next)) none s [] (TrialList.queueWire xs) [false] static)
      (cfg (some .done) (some false) s [] []
        (TrialList.queueWire (xs.filter (fun word=>SingletonPositive.positive word residual requests)).reverse) static):=by
    apply liftExact (scanLayout K) Phase.scan (fun _=>.done) SingletonPositive.machine (fun _=>rfl) ht
    · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
    · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
    · intro j hj;cases j with
      | gen b=>rfl
      | rev b=>cases b <;> first | rfl | exact (hj .input rfl).elim
      | scan b=>cases b <;> first | rfl | exact (hj .out rfl).elim
  exact ⟨1+n,by omega,ticks_join (ticks_one h1) h2⟩

def clock (K U L C w:ℕ) (requests:List Recount.Request) (residual:List Bool):ℕ:=
  C*SingleMaskEnum.oneClock K U+C*(7*L+11)+C*SingletonPositive.price w L requests residual+8

theorem encoded {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U w L:ℕ) (hU:∀i,r i≤U) (hK:0<K)
    (residual:List Bool) (requests:List Recount.Request)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<L) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w) (hl:∀box∈SingleMaskEnum.allMasks r,box.length=L):
    let C:=capacity (initialState r)
    let static:=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights L) requests residual
    ∃n≤clock K U L C w requests residual,Ticks (TM2.step machine) n
      (cfg (some (.gen (.mask (CellMask.firstPhase K)))) none (initialState r) [false] [false] [false] static)
      (cfg none (some false) (iterate (initialState r) C) [] []
        (TrialList.queueWire ((SingleMaskEnum.allMasks r).filter
          (fun word=>SingletonPositive.positive word residual requests)).reverse) static):=by
  intro C static
  let xs:=SingleMaskEnum.allMasks r
  obtain ⟨n,hn,h1⟩:=genRun r hr U hU hK static
  have h2:=revRun (iterate (initialState r) C) xs.reverse static
  rw [List.reverse_reverse] at h2
  have hlen:xs.length=C:=by simp [xs,SingleMaskEnum.allMasks,C]
  have hmap:(xs.reverse.map (fun x=>7*x.length+11)).sum=C*(7*L+11):=by
    rw [List.map_reverse,List.sum_reverse]
    have he:xs.map (fun x=>7*x.length+11)=xs.map (fun _=>7*L+11):=by
      apply List.map_congr_left;intro x hx;rw [hl x hx]
    rw [he]; change (xs.map (Function.const (List Bool) (7*L+11))).sum=_
    rw [List.map_const,List.sum_replicate,hlen];rfl
  rw [hmap] at h2
  obtain ⟨m,hm,h3⟩:=scanRun (iterate (initialState r) C) w L xs residual requests ha hres hw hc hl
  rw [hlen] at hm
  let out:=TrialList.queueWire (xs.filter (fun word=>SingletonPositive.positive word residual requests)).reverse
  have h4:TM2.step machine (cfg (some .done) (some false) (iterate (initialState r) C) [] [] out static)=
      some (cfg none (some false) (iterate (initialState r) C) [] [] out static):=rfl
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one h4)⟩
  unfold clock
  change n≤C*SingleMaskEnum.oneClock K U+1 at hn
  omega
end SharpSparseBases.Algorithm.Binary.SingletonGenerator
