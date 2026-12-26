module
public import SharpSparseBases.AlgorithmMachineClassRawQuery
import Mathlib.Tactic
/-! Standalone actual raw preparation prefix: copies protected radix
tails, computes class-local denominator and zero weights, halts before
any class scan or candidate mask is generated. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ClassRawPrefix
open Turing StackLinker CountedStackCompiler ClassRawQuery
open ConditionalTM2 (Ticks ticks_join ticks_one)
variable {h:ℕ}
def machine:Phase h→Stmt h
  | .prep q=>relocate (prepLayout h) Phase.prep (fun _=>phaseAt h 0) (ClassRawStatic.machine q)
  | .copy i q=>relocate (copyLayout i) (Phase.copy i) (fun _=>phaseAt h (i.val+1)) (CopyWord.machine q)
  | _=>.halt
theorem stack_calls (p:Phase h):stackCalls (machine p)≤3:=by
  cases p with
  | prep q=>rw [machine,relocate_calls];exact ClassRawStatic.stack_calls q
  | copy i q=>rw [machine,relocate_calls];exact CopyWord.stack_calls q
  | _=>simp [machine,stackCalls]
theorem copyStep (i:Fin h) (s:Bank h→List Bool) (word:List Bool)
    (hSource:s (radixKey i)=word) (hDest:s (duplicateKey i)=[]) (hSave:s .saved=[]) (hRev:s .rev=[]):
    Ticks (TM2.step ClassRawPrefix.machine) (3*word.length+4)
      (⟨some (.copy i (.read false)),none,s⟩:Cfg h)
      ⟨some (phaseAt h (i.val+1)),none,Function.update s (duplicateKey i) word⟩:=by
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next (copyLayout i) (Phase.copy i) (fun _=>phaseAt h (i.val+1))
    CopyWord.machine ClassRawPrefix.machine (fun _=>rfl) (CopyWord.encoded_forward_copy word none)
    (b:=⟨some (.copy i (.read false)),none,s⟩)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> first | exact hSource | exact hDest | exact hSave | exact hRev)
  have he:t=Function.update s (duplicateKey i) word:=by
    funext j
    by_cases hh:∃k,j=(copyLayout i).slot k
    · obtain ⟨k,rfl⟩:=hh
      have e:=congrFun hp k
      change List.map id _=_ at e
      rw [List.map_id] at e
      cases k with
      | source=>
        change t (radixKey i)=word at e
        change t (radixKey i)=Function.update s (duplicateKey i) word (radixKey i)
        rw [Function.update_of_ne (show radixKey i≠duplicateKey i from by intro he;cases he)]
        exact e.trans hSource.symm
      | saved=>
        change t .saved=[] at e
        change t .saved=Function.update s (duplicateKey i) word .saved
        rw [Function.update_of_ne (show Bank.saved≠duplicateKey i from by intro he;cases he)]
        exact e.trans hSave.symm
      | reverseCopy=>
        change t .rev=[] at e
        change t .rev=Function.update s (duplicateKey i) word .rev
        rw [Function.update_of_ne (show Bank.rev≠duplicateKey i from by intro he;cases he)]
        exact e.trans hRev.symm
      | forwardCopy=>
        change t (duplicateKey i)=word at e
        change t (duplicateKey i)=Function.update s (duplicateKey i) word (duplicateKey i)
        rw [Function.update_self]
        exact e
    · have h0:=hf j (fun k hk=>hh ⟨k,hk⟩)
      have hn:j≠duplicateKey i:=fun e=>hh ⟨.forwardCopy,e⟩
      rw [Function.update_of_ne hn]
      exact h0
  rw [he] at ht
  exact ht

theorem copyAllFrom (r:Fin h→ℕ) (s:Bank h→List Bool)
    (hsrc:∀i,s (radixKey i)=List.replicate (r i-1) false)
    (hdst:∀i,s (duplicateKey i)=[]) (hSave:s .saved=[]) (hRev:s .rev=[])
    (j n:ℕ) (hsum:j+n=h):
    Ticks (TM2.step ClassRawPrefix.machine) (copyPrice r j)
      (⟨some (phaseAt h j),none,loaded r s j⟩:Cfg h) ⟨some .sentinel,none,loaded r s (h)⟩:=by
  induction n generalizing j with
  | zero=>
    have hj:j=h:=by omega
    subst j
    have hp:(List.ofFn r).drop (h)=[]:=by apply List.drop_eq_nil_of_le;simp
    rw [copyPrice,hp]
    simp [phaseAt]
    exact Ticks.nil _
  | succ n ih=>
    have hj:j<h:=by omega
    let i:Fin h:=⟨j,hj⟩
    have hsrc':loaded r s j (radixKey i)=List.replicate (r i-1) false:=hsrc i
    have hdst':loaded r s j (duplicateKey i)=[]:=by
      change (if i.val<j then List.replicate (r i-1) false else s (duplicateKey i))=[]
      rw [ite_eq_right (by simp [i])]
      exact hdst i
    have h1:=copyStep i (loaded r s j) _ hsrc' hdst' hSave hRev
    rw [List.length_replicate,loaded_step r s j hj] at h1
    have h2:=ih (j+1) (by omega)
    have hp:(List.ofFn r).drop j=r i::(List.ofFn r).drop (j+1):=by
      rw [List.drop_eq_getElem_cons (by simpa using hj),List.getElem_ofFn]
    have hc:copyPrice r j=3*(r i-1)+4+copyPrice r (j+1):=by rw [copyPrice,hp];rfl
    rw [phaseAt,dite_eq_left hj,hc]
    exact ticks_join h1 h2
theorem copyAll (r:Fin h→ℕ) (s:Bank h→List Bool)
    (hsrc:∀i,s (radixKey i)=List.replicate (r i-1) false)
    (hdst:∀i,s (duplicateKey i)=[]) (hSave:s .saved=[]) (hRev:s .rev=[]):
    Ticks (TM2.step ClassRawPrefix.machine) (copyPrice r 0)
      (⟨some (phaseAt h 0),none,s⟩:Cfg h) ⟨some .sentinel,none,loaded r s (h)⟩:=by
  have h0:loaded r s 0=s:=by
    funext k
    cases k with
    | child k=>cases k with
      | gen k=>cases k with
        | axis k=>cases k <;> simp [loaded,duplicateKey]
        | _=>rfl
      | scan k=>rfl
    | _=>rfl
  have H:=copyAllFrom r s hsrc hdst hSave hRev 0 (h) (by simp)
  rw [h0] at H
  exact H




def input (r:Fin h→ℕ) (w:ℕ) (requests:List Recount.Request) (residual:List Bool):Cfg h:=
  ⟨some (.prep (.copy (.read true))),none,Function.update (owners r w 0 requests residual) .target []⟩

def prepared (r:Fin h→ℕ) (w:ℕ) (requests:List Recount.Request) (residual:List Bool):Bank h→List Bool
  | .axis i=>List.replicate (r i) true | .radix i=>List.replicate (r i-1) false | .unit=>bits w 1
  | .static f=>TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights (List.ofFn r).sum) requests residual f
  | .child (.gen (.axis (.hi i)))=>List.replicate (r i-1) false
  | _=>[]

theorem encoded (r:Fin h→ℕ) (w:ℕ) (requests:List Recount.Request) (residual:List Bool):
    Ticks (TM2.step machine) (ClassRawStatic.price r w+copyPrice r 0+1)
      (input r w requests residual) ⟨none,none,prepared r w requests residual⟩:=by
  obtain ⟨s,hs,sP,sF⟩:=halt_to_next (prepLayout h) Phase.prep (fun _=>phaseAt h 0)
    ClassRawStatic.machine machine (fun _=>rfl) (ClassRawStatic.encoded r w)
    (b:=input r w requests residual)
    (by
      refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> rfl)
  have seq (k:ClassRawStatic.Bank h):s (prepSlot k)=(ClassRawStatic.output r w).stk k:=by
    have H:=congrFun sP k;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have sRad:∀i,s (radixKey i)=List.replicate (r i-1) false:=fun i=>sF _ (by intro k e;cases k <;> cases e)
  have sFresh:∀k:ClassDense.Bank h,s (.child k)=[]:=fun k=>sF _ (by intro j e;cases j <;> cases e)
  have sSave:s .saved=[]:=sF _ (by intro k e;cases k <;> cases e)
  have sRev:s .rev=[]:=sF _ (by intro k e;cases k <;> cases e)
  have sTarget:s .target=[]:=sF _ (by intro k e;cases k <;> cases e)
  have staticS (f:TrialEvaluate.Field):s (.static f)=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights (List.ofFn r).sum) requests residual f:=by
    cases f with
    | incidence=>exact sF _ (by intro k e;cases k <;> cases e)
    | residual=>exact sF _ (by intro k e;cases k <;> cases e)
    | D=>exact seq .D
    | weights=>exact seq .weights
    | zeroNum=>exact seq .zeroNum
    | zeroCount=>exact seq .zeroCount
  have hCopy:=copyAll r s sRad (fun i=>sFresh _) sSave sRev
  have he:loaded r s h=prepared r w requests residual:=by
    funext k
    cases k with
    | axis i=>exact seq (.axis i)
    | radix i=>exact sRad i
    | unit=>exact seq .unit
    | static f=>exact staticS f
    | target=>exact sTarget
    | saved=>exact sSave
    | rev=>exact sRev
    | prep k=>cases k with
      | copyTemp k=>exact seq (.copyTemp k)
      | costTemp k=>exact seq (.costTemp k)
      | _=>exact sF _ (by intro j e;cases j <;> cases e)
    | child k=>cases k with
      | gen k=>cases k with
        | axis k=>cases k with
          | hi i=>simp [loaded,prepared,i.isLt]
          | lo i=>exact sFresh _
        | _=>exact sFresh _
      | scan k=>exact sFresh _
  rw [he] at hCopy
  have hf:TM2.step machine (⟨some .sentinel,none,prepared r w requests residual⟩:Cfg h)=
      some ⟨none,none,prepared r w requests residual⟩:=rfl
  exact ticks_join (ticks_join hs hCopy) (ticks_one hf)
end SharpSparseBases.Algorithm.Binary.ClassRawPrefix
