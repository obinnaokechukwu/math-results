module
public import SharpSparseBases.AlgorithmMachineClassRawStatic
public import SharpSparseBases.AlgorithmMachineRawRationalGlobal
import Mathlib.Tactic
/-! Actual class membership query from raw physical source fields.
The odometer uses reversed axis order (the caller aliases that order
to preserved raw radix/size owners), and each radix tail is charged
forward-copied into fresh physical class odometer scratch. The class
queue sentinel, D=1 and zero cost word are really emitted. Actual
source incidence and residual and original trial costs are retained by
the host frame. Output is the literal dense class table, not an oracle. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ClassRawQuery
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open LocalOdometer (initialState iterate capacity)
inductive Bank (h:ℕ) | axis (i:Fin h) | radix (i:Fin h) | unit |
  static (f:TrialEvaluate.Field) | target | saved | rev |
  prep (k:ClassRawStatic.Bank h) | child (k:ClassDense.Bank h)
deriving DecidableEq,Repr,Fintype
inductive Phase (h:ℕ) | prep (q:ClassRawStatic.Phase h) |
  copy (i:Fin h) (q:CopyWord.Phase) | sentinel | run (q:ClassDense.Phase h) | done
deriving DecidableEq,Repr
instance (h:ℕ):Inhabited (Phase h):=⟨.done⟩
abbrev Alphabet (h:ℕ) (_:Bank h):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (h:ℕ):=TM2.Cfg (Alphabet h) (Phase h) Register
abbrev Stmt (h:ℕ):=TM2.Stmt (Alphabet h) (Phase h) Register
variable {h:ℕ}
def prepSlot:ClassRawStatic.Bank h→Bank h
  | .axis i=>.axis i | .unit=>.unit | .zeroNum=>.static .zeroNum | .zeroCount=>.static .zeroCount
  | .D=>.static .D | .weights=>.static .weights | k=>.prep k
def prepBack:Bank h→ClassRawStatic.Bank h
  | .axis i=>.axis i | .unit=>.unit | .static .zeroNum=>.zeroNum | .static .zeroCount=>.zeroCount
  | .static .D=>.D | .static .weights=>.weights | .prep k=>k | _=>.D
theorem prep_inverse:Function.LeftInverse (prepBack (h:=h)) prepSlot:=by intro k;cases k <;> rfl
def prepLayout (h:ℕ):Layout (ClassRawStatic.Alphabet h) (Alphabet h):=
  ⟨⟨prepSlot,prep_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def radixKey (i:Fin h):Bank h:=.radix i
def duplicateKey (i:Fin h):Bank h:=.child (.gen (.axis (.hi i)))
def copySlot (i:Fin h):CopyWord.Bank→Bank h
  | .source=>radixKey i | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>duplicateKey i
def copyLayout (i:Fin h):Layout CopyWord.Alphabet (Alphabet h):=
  ⟨⟨copySlot i,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def classSlot:ClassDense.Bank h→Bank h
  | .scan (.child (.eval (.static f)))=>.static f
  | .scan .target=>.target
  | k=>.child k
def classBack:Bank h→ClassDense.Bank h
  | .static f=>.scan (.child (.eval (.static f))) | .target=>.scan .target | .child k=>k | _=>.scan .target
theorem class_inverse:Function.LeftInverse (classBack (h:=h)) classSlot:=by
  intro k
  cases k with
  | gen k=>rfl
  | scan k=>
    cases k with
    | child k=>
      cases k with
      | eval k=>cases k <;> rfl
      | _=>rfl
    | _=>rfl
def classLayout (h:ℕ):Layout (@ClassDense.Alphabet h) (Alphabet h):=
  ⟨⟨classSlot,class_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def phaseAt (h n:ℕ):Phase h:=if hn:n<h then .copy ⟨n,hn⟩ (.read false) else .sentinel
def machine:Phase h→Stmt h
  | .prep q=>relocate (prepLayout h) Phase.prep (fun _=>phaseAt h 0) (ClassRawStatic.machine q)
  | .copy i q=>relocate (copyLayout i) (Phase.copy i) (fun _=>phaseAt h (i.val+1)) (CopyWord.machine q)
  | .sentinel=>.push (.child (.gen .queue)) (fun _=>false) (.goto fun _=>.run (.gen (.mask (CellMask.firstPhase h))))
  | .run q=>relocate (classLayout h) Phase.run (fun _=>.done) (ClassDense.machine q)
  | .done=>.halt
def owners (r:Fin h→ℕ) (w target:ℕ) (requests:List Recount.Request) (residual:List Bool):Bank h→List Bool
  | .axis i=>List.replicate (r i) true | .radix i=>List.replicate (r i-1) false | .unit=>bits w 1
  | .static .incidence=>Recount.recountWire requests | .static .residual=>residual
  | .static .zeroNum | .static .zeroCount=>bits w 0
  | .target=>LevelMatch.tok target | _=>[]
def input (r:Fin h→ℕ) (w target:ℕ) (requests:List Recount.Request) (residual:List Bool):Cfg h:=
  ⟨some (.prep (.copy (.read true))),none,owners r w target requests residual⟩
theorem duplicateKey_inj:Function.Injective (duplicateKey (h:=h)):=by
  intro a b e
  exact LocalOdometer.Bank.hi.inj (SingleMaskEnum.Bank.axis.inj (ClassDense.Bank.gen.inj (Bank.child.inj e)))
theorem copyStep (i:Fin h) (s:Bank h→List Bool) (word:List Bool)
    (hSource:s (radixKey i)=word) (hDest:s (duplicateKey i)=[]) (hSave:s .saved=[]) (hRev:s .rev=[]):
    Ticks (TM2.step machine) (3*word.length+4)
      (⟨some (.copy i (.read false)),none,s⟩:Cfg h)
      ⟨some (phaseAt h (i.val+1)),none,Function.update s (duplicateKey i) word⟩:=by
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next (copyLayout i) (Phase.copy i) (fun _=>phaseAt h (i.val+1))
    CopyWord.machine machine (fun _=>rfl) (CopyWord.encoded_forward_copy word none)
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

def loaded (r:Fin h→ℕ) (s:Bank h→List Bool) (n:ℕ):Bank h→List Bool
  | .child (.gen (.axis (.hi i)))=>if i.val<n then List.replicate (r i-1) false else s (duplicateKey i)
  | k=>s k

theorem loaded_step (r:Fin h→ℕ) (s:Bank h→List Bool) (n:ℕ) (hn:n<h):
    Function.update (loaded r s n) (duplicateKey ⟨n,hn⟩) (List.replicate (r ⟨n,hn⟩-1) false)=loaded r s (n+1):=by
  funext k
  by_cases he:k=duplicateKey ⟨n,hn⟩
  · subst k;simp [loaded,duplicateKey]
  · rw [Function.update_of_ne he]
    cases k with
    | child k=>cases k with
      | gen k=>cases k with
        | axis k=>cases k with
          | hi i=>
            have hi:i.val≠n:=by intro e;have hi:i=⟨n,hn⟩:=Fin.ext e;subst i;exact he rfl
            have hm:i.val<n↔i.val<n+1:=by omega
            simp [loaded,hm]
          | lo i=>rfl
        | _=>rfl
      | scan k=>rfl
    | _=>rfl

def copyPrice (r:Fin h→ℕ) (n:ℕ):ℕ:=
  (((List.ofFn r).drop n).map fun a=>3*(a-1)+4).sum
theorem copyAllFrom (r:Fin h→ℕ) (s:Bank h→List Bool)
    (hsrc:∀i,s (radixKey i)=List.replicate (r i-1) false)
    (hdst:∀i,s (duplicateKey i)=[]) (hSave:s .saved=[]) (hRev:s .rev=[])
    (j n:ℕ) (hsum:j+n=h):
    Ticks (TM2.step machine) (copyPrice r j)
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
    Ticks (TM2.step machine) (copyPrice r 0)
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



def denseKey (h:ℕ):Bank h:=.child (.scan .dense)
def queueKey (h:ℕ):Bank h:=.child (.gen .queue)
theorem encoded_query (r:Fin h→ℕ) (hr:∀i,0<r i) (U w target:ℕ) (hU:∀i,r i≤U) (hh:0<h)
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
      z .target=LevelMatch.tok target:=by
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
    ticks_join (ticks_join (ticks_join (ticks_join hs hCopy) hseed) hz) hstop,eq (.scan .dense),?_,?_,?_,eq (.scan .target)⟩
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
end SharpSparseBases.Algorithm.Binary.ClassRawQuery
