module
public import SharpSparseBases.AlgorithmMachineClassRawPrefix
public import SharpSparseBases.AlgorithmMachineSingletonGeneratorSource
import Mathlib.Tactic
/-! Raw protected dimension owners and retained incidence feed the actual
singleton generator. Class-local costs are paid by the raw prefix;
three queue sentinels are pushed by an actual transition. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawSingleton
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open LocalOdometer (State initialState iterate capacity)
inductive Bank (h:ℕ) | raw (k:ClassRawQuery.Bank h) | gen (k:SingletonGenerator.Bank h)
deriving DecidableEq,Repr,Fintype
inductive Phase (h:ℕ) | prep (p:ClassRawQuery.Phase h) | seed | run (p:SingletonGenerator.Phase h) | done
deriving DecidableEq,Repr
instance (h:ℕ):Inhabited (Phase h):=⟨.done⟩
abbrev Alphabet (h:ℕ) (_:Bank h):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (h:ℕ):=TM2.Cfg (Alphabet h) (Phase h) Register
abbrev Stmt (h:ℕ):=TM2.Stmt (Alphabet h) (Phase h) Register
variable {h:ℕ}
def rawLayout (h:ℕ):Layout (ClassRawQuery.Alphabet h) (Alphabet h):=
  ⟨⟨Bank.raw,fun _ _ e=>Bank.raw.inj e⟩,fun _=>Equiv.refl Bool⟩
def genSlot:SingletonGenerator.Bank h→Bank h
  | .gen k=>.raw (.child (.gen k))
  | .scan (.child (.eval (.static f)))=>.raw (.static f)
  | k=>.gen k
def genBack:Bank h→SingletonGenerator.Bank h
  | .raw (.child (.gen k))=>.gen k
  | .raw (.static f)=>.scan (.child (.eval (.static f)))
  | .gen k=>k
  | _=>.scan .out
theorem gen_inverse:Function.LeftInverse (genBack (h:=h)) genSlot:=by
  intro k;cases k with
  | gen k=>rfl
  | rev k=>rfl
  | scan k=>cases k with
    | child k=>cases k with
      | eval k=>cases k <;> rfl
      | _=>rfl
    | _=>rfl
def genLayout (h:ℕ):Layout (@SingletonGenerator.Alphabet h) (Alphabet h):=
  ⟨⟨genSlot,gen_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def queueKey(h:ℕ):Bank h:=genSlot (.scan .out)
def machine:Phase h→Stmt h
  | .prep p=>relocate (rawLayout h) Phase.prep (fun _=>.seed) (ClassRawPrefix.machine p)
  | .seed=>.push (genSlot (.gen .queue)) (fun _=>false)
      (.push (genSlot (.rev .out)) (fun _=>false)
      (.push (genSlot (.scan .out)) (fun _=>false)
      (.goto fun _=>.run (.gen (.mask (CellMask.firstPhase h))))))
  | .run p=>relocate (genLayout h) Phase.run (fun _=>.done) (SingletonGenerator.machine p)
  | .done=>.halt
def input (r:Fin h→ℕ) (w:ℕ) (req:List Recount.Request) (residual:List Bool):Cfg h:=
  ⟨some (.prep (.prep (.copy (.read true)))),none,fun
    | .raw k=>(ClassRawPrefix.input r w req residual).stk k
    | .gen _=>[]⟩
def prepared (r:Fin h→ℕ) (w:ℕ) (req:List Recount.Request) (residual:List Bool):Bank h→List Bool
  | .raw k=>ClassRawPrefix.prepared r w req residual k
  | .gen _=>[]
def seeded (r:Fin h→ℕ) (w:ℕ) (req:List Recount.Request) (residual:List Bool):Bank h→List Bool:=
  Function.update (Function.update (Function.update (prepared r w req residual)
    (genSlot (.gen .queue)) [false]) (genSlot (.rev .out)) [false]) (genSlot (.scan .out)) [false]
theorem stack_calls (p:Phase h):stackCalls (machine p)≤4:=by
  cases p with
  | prep p=>rw [machine,relocate_calls];exact (ClassRawPrefix.stack_calls p).trans (by decide)
  | run p=>rw [machine,relocate_calls];exact SingletonGenerator.stack_calls p
  | _=>simp [machine,stackCalls]
theorem prepRun (r:Fin h→ℕ) (w:ℕ) (req:List Recount.Request) (residual:List Bool):
    Ticks (TM2.step machine) (ClassRawStatic.price r w+ClassRawQuery.copyPrice r 0+1)
      (input r w req residual) ⟨some .seed,none,prepared r w req residual⟩:=by
  obtain ⟨s,hs,hproj,hframe⟩:=halt_to_next (rawLayout h) Phase.prep (fun _=>.seed)
    ClassRawPrefix.machine machine (fun _=>rfl) (ClassRawPrefix.encoded r w req residual)
    (b:=input r w req residual)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have he:s=prepared r w req residual:=by
    funext k;cases k with
    | raw k=>have H:=congrFun hproj k;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | gen k=>exact hframe _ (by intro i e;cases e)
  rw [he] at hs;exact hs
theorem seedStep (r:Fin h→ℕ) (w:ℕ) (req:List Recount.Request) (residual:List Bool):
    TM2.step machine (⟨some .seed,none,prepared r w req residual⟩:Cfg h)=
      some ⟨some (.run (.gen (.mask (CellMask.firstPhase h)))),none,seeded r w req residual⟩:=by
  simp [TM2.step,TM2.stepAux,machine,seeded,prepared,genSlot,ClassRawPrefix.prepared]
theorem prepared_project (r:Fin h→ℕ) (w:ℕ) (req:List Recount.Request) (residual:List Bool):
    project (genLayout h) (seeded r w req residual)=
      (SingletonGenerator.cfg (some (.gen (.mask (CellMask.firstPhase h)))) none (initialState r) [false] [false] [false]
        (TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights (List.ofFn r).sum) req residual)).stk:=by
  funext k;change List.map id _=_;rw [List.map_id]
  cases k with
  | gen k=>
    cases k with
    | axis k=>cases k <;> rfl
    | _=>rfl
  | rev k=>cases k <;> rfl
  | scan k=>cases k with
    | child k=>cases k with
      | eval k=>cases k with
        | build k=>cases k <;> rfl
        | _=>rfl
      | load k=>cases k <;> rfl
      | classify k=>cases k <;> rfl
    | _=>rfl
def clock (r:Fin h→ℕ) (U w:ℕ) (req:List Recount.Request) (residual:List Bool):ℕ:=
  ClassRawStatic.price r w+ClassRawQuery.copyPrice r 0+3+
    SingletonGenerator.clock h U (List.ofFn r).sum (capacity (initialState r)) w req residual
theorem encoded (r:Fin h→ℕ) (hr:∀i,0<r i) (U w:ℕ) (hU:∀i,r i≤U) (hh:0<h)
    (requests:List Recount.Request) (residual:List Bool)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<(List.ofFn r).sum) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w):
    let out:=TrialList.queueWire ((SingleMaskEnum.allMasks r).filter
      (fun word=>SingletonPositive.positive word residual requests)).reverse
    ∃n≤clock r U w requests residual,∃s,
      Ticks (TM2.step machine) n (input r w requests residual) ⟨none,some false,s⟩ ∧
      s (queueKey h)=out ∧
      (∀i,s (.raw (.axis i))=List.replicate (r i) true) ∧
      (∀i,s (.raw (.radix i))=List.replicate (r i-1) false) ∧
      s (.raw .unit)=bits w 1 ∧
      (∀f,s (.raw (.static f))=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights (List.ofFn r).sum) requests residual f) ∧
      project (genLayout h) s=(SingletonGenerator.cfg none (some false) (iterate (initialState r) (capacity (initialState r))) [] [] out
         (TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights (List.ofFn r).sum) requests residual)).stk ∧
      (∀j,(∀k,j≠genSlot k)→s j=seeded r w requests residual j):=by
  intro out
  have h1:=prepRun r w requests residual
  have h2:=ticks_one (seedStep r w requests residual)
  obtain ⟨n,hn,hgen⟩:=SingletonGenerator.encoded r hr U w (List.ofFn r).sum hU hh residual requests ha hres hw hc
    (ClassDense.allMasks_length r hr)
  obtain ⟨s,hs,hproj,hframe⟩:=halt_to_next (genLayout h) Phase.run (fun _=>.done)
    SingletonGenerator.machine machine (fun _=>rfl) hgen
    (b:=⟨some (.run (.gen (.mask (CellMask.firstPhase h)))),none,seeded r w requests residual⟩)
    ⟨rfl,rfl,prepared_project r w requests residual⟩
  have hf:TM2.step machine (⟨some .done,some false,s⟩:Cfg h)=some ⟨none,some false,s⟩:=rfl
  refine ⟨_,?_,s,ticks_join (ticks_join (ticks_join h1 h2) hs) (ticks_one hf),?_,?_,?_,?_,?_,?_,?_⟩
  · unfold clock;omega
  · have H:=congrFun hproj (.scan .out);change List.map id _=_ at H;rw [List.map_id] at H;exact H
  · intro i
    have H:=hframe (.raw (.axis i)) (by intro k e;cases k with
      | gen k=>cases e
      | rev k=>cases e
      | scan k=>cases k with
        | child k=>cases k with
          | eval k=>cases k <;> cases e
          | _=>cases e
        | _=>cases e)
    exact H
  · intro i
    have H:=hframe (.raw (.radix i)) (by intro k e;cases k with
      | gen k=>cases e
      | rev k=>cases e
      | scan k=>cases k with
        | child k=>cases k with
          | eval k=>cases k <;> cases e
          | _=>cases e
        | _=>cases e)
    exact H
  · have H:=hframe (.raw .unit) (by intro k e;cases k with
      | gen k=>cases e
      | rev k=>cases e
      | scan k=>cases k with
        | child k=>cases k with
          | eval k=>cases k <;> cases e
          | _=>cases e
        | _=>cases e)
    exact H
  · intro f
    have H:=congrFun hproj (.scan (.child (.eval (.static f))))
    change List.map id _=_ at H;rw [List.map_id] at H;exact H
  · exact hproj
  · exact hframe
end SharpSparseBases.Algorithm.Binary.RawSingleton
