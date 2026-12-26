module
public import SharpSparseBases.AlgorithmMachineClassRawQuery
import Mathlib.Tactic
/-! The original exact source query proof with the additional unit
frame root needed for repeated physical invocation. The frozen original
query API remains byte-identical. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ClassRawQuery
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open LocalOdometer (initialState iterate capacity)
variable {h:ℕ}
theorem encoded_query_full_frame (r:Fin h→ℕ) (hr:∀i,0<r i) (U w target:ℕ) (hU:∀i,r i≤U) (hh:0<h)
    (requests:List Recount.Request) (residual:List Bool)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<(List.ofFn r).sum) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w):
    let L:=(List.ofFn r).sum
    let C:=capacity (initialState r)
    ∃ n≤ClassRawStatic.price r w+copyPrice r 0+1+ClassDense.clock h U L C w target requests residual+1,∃ z,
      Ticks (TM2.step machine) n (input r w target requests residual) ⟨none,some false,z⟩ ∧
      z (denseKey h)=ClassDense.denseTable r residual requests target ∧
      (∀ i,z (.radix i)=List.replicate (r i-1) false) ∧
      (∀i,z (.axis i)=List.replicate (r i) true) ∧
      (∀f,z (.static f)=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights L) requests residual f) ∧
      z .target=LevelMatch.tok target ∧ z .unit=bits w 1:=by
  intro L C
  obtain ⟨s,hs,sP,sF⟩:=halt_to_next (prepLayout h) Phase.prep (fun _=>phaseAt h 0)
    ClassRawStatic.machine machine (fun _=>rfl) (ClassRawStatic.encoded r w)
    (b:=input r w target requests residual)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl)
  have seq (k:ClassRawStatic.Bank h):s (prepSlot k)=(ClassRawStatic.output r w).stk k:=by
    have H:=congrFun sP k;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have sRad:∀i,s (radixKey i)=List.replicate (r i-1) false:=fun i=>sF _ (by intro k e;cases k <;> cases e)
  have sFresh:∀k:ClassDense.Bank h,s (.child k)=[]:=fun k=>sF _ (by intro j e;cases j <;> cases e)
  have sSave:s .saved=[]:=sF _ (by intro k e;cases k <;> cases e)
  have sRev:s .rev=[]:=sF _ (by intro k e;cases k <;> cases e)
  have sTarget:s .target=LevelMatch.tok target:=sF _ (by intro k e;cases k <;> cases e)
  have staticS (f:TrialEvaluate.Field):s (.static f)=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights L) requests residual f:=by
    cases f with
    | incidence=>exact sF _ (by intro k e;cases k <;> cases e)
    | residual=>exact sF _ (by intro k e;cases k <;> cases e)
    | D=>exact seq .D
    | weights=>exact seq .weights
    | zeroNum=>exact seq .zeroNum
    | zeroCount=>exact seq .zeroCount
  have hCopy:=copyAll r s sRad (fun i=>sFresh _) sSave sRev
  let b:=loaded r s h
  let a:=Function.update b (queueKey h) [false]
  have bq:b (queueKey h)=[]:=sFresh _
  have hseed:Ticks (TM2.step machine) 1 (⟨some .sentinel,none,b⟩:Cfg h)
      ⟨some (.run (.gen (.mask (CellMask.firstPhase h)))),none,a⟩:=by
    apply ticks_one
    change b (.child (.gen .queue))=[] at bq
    simp [TM2.step,TM2.stepAux,machine,bq,a,queueKey]
  have aStatic (f:TrialEvaluate.Field):a (.static f)=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights L) requests residual f:=by
    dsimp only [a]
    rw [Function.update_of_ne (by intro e;cases e)]
    exact staticS f
  have aTarget:a .target=LevelMatch.tok target:=by
    dsimp only [a]
    rw [Function.update_of_ne (by intro e;cases e)];exact sTarget
  have aHigh (i:Fin h):a (duplicateKey i)=List.replicate (r i-1) false:=by
    dsimp only [a]
    rw [Function.update_of_ne (by intro e;cases e)]
    simp [b,loaded,duplicateKey,i.isLt]
  have aQ:a (queueKey h)=[false]:=Function.update_self ..
  have aFresh (k:ClassDense.Bank h) (hk:k≠.gen .queue) (hi:∀i,k≠.gen (.axis (.hi i))):a (.child k)=[]:=by
    dsimp only [a]
    rw [Function.update_of_ne (by intro e;exact hk (Bank.child.inj e))]
    change loaded r s h (.child k)=[]
    cases k with
    | gen k=>cases k with
      | axis k=>cases k with
        | hi i=>exact False.elim (hi i rfl)
        | lo i=>exact sFresh _
      | _=>exact sFresh _
    | scan k=>exact sFresh _
  have hl:∀box∈SingleMaskEnum.allMasks r,box.length=L:=ClassDense.allMasks_length r hr
  obtain ⟨n,hn,hT⟩:=ClassDense.encoded_dense r hr U w L target hU hh residual requests ha hres hw hc hl
  have hinput:∀k,a (classSlot k)=(ClassDense.cfg (some (.gen (.mask (CellMask.firstPhase h)))) none
      (initialState r) [false] [] (TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights L) requests residual) target).stk k:=by
    intro k
    cases k with
    | gen k=>
      cases k with
      | axis k=>cases k with
        | hi i=>exact aHigh i
        | lo i=>exact aFresh _ (by intro e;cases e) (by intro i e;cases e)
      | queue=>exact aQ
      | _=>exact aFresh _ (by intro e;cases e) (by intro i e;cases e)
    | scan k=>
      cases k with
      | child k=>
        cases k with
        | eval k=>
          cases k with
          | static f=>exact aStatic f
          | build k=>cases k <;> exact aFresh _ (by intro e;cases e) (by intro i e;cases e)
          | _=>exact aFresh _ (by intro e;cases e) (by intro i e;cases e)
        | load k=>cases k <;> exact aFresh _ (by intro e;cases e) (by intro i e;cases e)
        | classify k=>cases k <;> exact aFresh _ (by intro e;cases e) (by intro i e;cases e)
      | target=>exact aTarget
      | _=>exact aFresh _ (by intro e;cases e) (by intro i e;cases e)
  obtain ⟨z,hz,zP,zF⟩:=halt_to_next (classLayout h) Phase.run (fun _=>.done) ClassDense.machine machine
    (fun _=>rfl) hT (b:=⟨some (.run (.gen (.mask (CellMask.firstPhase h)))),none,a⟩)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];exact hinput k)
  have eq (k:ClassDense.Bank h):z (classSlot k)=(ClassDense.cfg none (some false) (iterate (initialState r) C) []
      (ClassDense.denseTable r residual requests target) (TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights L) requests residual) target).stk k:=by
    have H:=congrFun zP k;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have hstop:Ticks (TM2.step machine) 1 (⟨some .done,some false,z⟩:Cfg h) ⟨none,some false,z⟩:=ticks_one rfl
  change n≤ClassDense.clock h U L C w target requests residual at hn
  refine ⟨ClassRawStatic.price r w+copyPrice r 0+1+n+1,by omega,z,
    ticks_join (ticks_join (ticks_join (ticks_join hs hCopy) hseed) hz) hstop,eq (.scan .dense),?_,?_,?_,eq (.scan .target),?_⟩
  · intro i
    have H:=zF (.radix i) (by intro k e;cases k with | gen k=>cases e | scan k=>cases k with
      | child k=>cases k with | eval k=>cases k <;> cases e | _=>cases e
      | _=>cases e)
    rw [H]
    dsimp only [a]
    rw [Function.update_of_ne (by intro e;cases e)]
    exact sRad i
  · intro i
    have H:=zF (.axis i) (by intro k e;cases k with | gen k=>cases e | scan k=>cases k with
      | child k=>cases k with | eval k=>cases k <;> cases e | _=>cases e
      | _=>cases e)
    rw [H]
    dsimp only [a]
    rw [Function.update_of_ne (by intro e;cases e)]
    exact seq (.axis i)
  · intro f
    exact eq (.scan (.child (.eval (.static f))))

  · have H:=zF .unit (by
      intro k e
      cases k with
      | gen k=>cases e
      | scan k=>cases k with
        | child k=>cases k with | eval k=>cases k <;> cases e | _=>cases e
        | _=>cases e)
    rw [H]
    dsimp only [a]
    rw [Function.update_of_ne (by intro e;cases e)]
    exact seq .unit
end SharpSparseBases.Algorithm.Binary.ClassRawQuery
