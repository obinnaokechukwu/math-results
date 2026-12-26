module
public import SharpSparseBases.AlgorithmMachineSelectedMultiplier
public import SharpSparseBases.AlgorithmMachineCopyWord
public import SharpSparseBases.AlgorithmMachineReverseMove
import Mathlib.Tactic
/-! Actual one cleared axis numerator from the retained denominator
stream and original raw little-endian numerator. The selected index is
produced by finite paid pushes, numerator reversed by a true copy, and
multiplication uses every other denominator in the retained stream.
Result physically restored to little-endian output. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AxisSelectedWeight
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | selected (b:SelectedMultiplier.Bank) | numerator | saved | forward | out
deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | seed (j:Fin K) | copy (p:CopyWord.Phase) | run (p:SelectedMultiplier.Phase)
  | move (p:ReverseMove.Phase) | done deriving DecidableEq, Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg Alphabet (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt Alphabet (Phase K) Register

def indexBank:Bank:=.selected (.inr .index)
def numBank:Bank:=.selected (.inl (.inl (.inl .multiplier)))
def productBank:Bank:=.selected (.inl (.inr ()))
def copySlot:CopyWord.Bank→Bank
  | .source=>.numerator | .saved=>.saved | .reverseCopy=>numBank | .forwardCopy=>.forward
def copyLayout:Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def runLayout:Layout SelectedMultiplier.Alphabet Alphabet:=
  ⟨⟨Bank.selected,fun _ _ h=>Bank.selected.inj h⟩,fun _=>Equiv.refl Bool⟩
def moveSlot:ReverseMove.Bank→Bank | .word=>productBank | .out=>.out
def moveLayout:Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨moveSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def go {K:ℕ} (p:Phase K):Stmt K:=.goto fun _=>p
def machine {K:ℕ} (i:Fin K):Phase K→Stmt K
  | .seed j=>if h:j.val+1≤ i.val then .push indexBank (fun _=>false) (go (.seed ⟨j.val+1,by have:=i.isLt;omega⟩))
    else go (.copy (.read true))
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.run (.select (.head false))) (CopyWord.machine p)
  | .run p=>relocate runLayout Phase.run (fun _=>.move .move) (SelectedMultiplier.machine p)
  | .move p=>relocate moveLayout Phase.move (fun _=>.done) (ReverseMove.machine p)
  | .done=>.halt
def owners (numerator denStream index reversedNum product out:List Bool):Bank→List Bool
  | .numerator=>numerator | .out=>out
  | .selected b=>SelectedMultiplier.owners
      (PreparedMultiplier.owners (MultiplierProduct.owners reversedNum [] [] [] []) product) denStream index b
  | _=>[]
def cfg {K:ℕ} (p:Option (Phase K)) (v:Register) (numerator denStream index reversedNum product out:List Bool):Cfg K:=
  ⟨p,v,owners numerator denStream index reversedNum product out⟩
theorem stack_calls {K:ℕ} (i:Fin K) (p:Phase K):stackCalls (machine i p)≤3:=by
  cases p with
  | seed j=>by_cases h:j.val+1≤ i.val <;> simp [machine,h,go,stackCalls]
  | copy p=>rw [machine,relocate_calls];exact CopyWord.stack_calls p
  | run p=>rw [machine,relocate_calls];exact SelectedMultiplier.stack_calls p
  | move p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | done=>simp [machine,stackCalls]
theorem liftExact {J P:Type} [DecidableEq J]
    {h:ℕ}
    (i:Fin h) (e:Layout (fun _:J=>Bool) Alphabet) (tag:P→Phase h) (finish:Register→Phase h)
    (child:P→TM2.Stmt (fun _:J=>Bool) P Register)
    (code:∀p,machine i (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:J=>Bool) P Register} {v:Register} {s:J→List Bool}
    (ht:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step (machine i)) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child (machine i) code ht ha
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


set_option linter.unusedSimpArgs false in
theorem seedStep {K:ℕ} (i j:Fin K) (h:j.val+1≤ i.val) (numerator denStream:List Bool) (v:Register):
    TM2.step (machine i) (cfg (some (.seed j)) v numerator denStream (List.replicate j.val false) [] [] [])=
      some (cfg (some (.seed ⟨j.val+1,by have:=i.isLt;omega⟩)) v numerator denStream (List.replicate (j.val+1) false) [] [] []):=by
  simp [TM2.step,TM2.stepAux,machine,h,go,cfg,owners,indexBank,SelectedMultiplier.owners,DenominatorSelect.owners,Function.update,List.replicate_succ]
  funext k;cases k with
  | selected b=>cases b with
    | inl b=>rfl
    | inr b=>cases b <;> rfl
  | _=>rfl

theorem seedEnd {K:ℕ} (i:Fin K) (numerator denStream:List Bool) (v:Register):
    TM2.step (machine i) (cfg (some (.seed i)) v numerator denStream (List.replicate i.val false) [] [] [])=
      some (cfg (some (.copy (.read true))) v numerator denStream (List.replicate i.val false) [] [] []):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg]

theorem seedRun {K:ℕ} (i j:Fin K) (h:j.val≤ i.val) (numerator denStream:List Bool) (v:Register):
    Ticks (TM2.step (machine i)) (i.val-j.val+1)
      (cfg (some (.seed j)) v numerator denStream (List.replicate j.val false) [] [] [])
      (cfg (some (.copy (.read true))) v numerator denStream (List.replicate i.val false) [] [] []):=by
  by_cases he:j=i
  · subst j
    simpa using ticks_one (seedEnd i numerator denStream v)
  · have hj:j.val+1≤ i.val:=by have H:j.val≠i.val:=fun hval=>he (Fin.ext hval);omega
    have h1:=ticks_one (seedStep i j hj numerator denStream v)
    have h2:=seedRun i ⟨j.val+1,by have:=i.isLt;omega⟩ hj numerator denStream v
    have H:i.val-j.val+1=1+(i.val-(j.val+1)+1):=by omega
    rw [H]
    exact ticks_join h1 h2
termination_by i.val-j.val
decreasing_by omega

theorem copyRun {K:ℕ} (i:Fin K) (numerator denStream:List Bool) (v:Register):
    Ticks (TM2.step (machine i)) (2*numerator.length+3)
      (cfg (some (.copy (.read true))) v numerator denStream (List.replicate i.val false) [] [] [])
      (cfg (some (.run (.select (.head false)))) none numerator denStream (List.replicate i.val false) numerator.reverse [] []):=by
  have h:=CopyWord.encoded_reverse_copy numerator v
  apply liftExact i copyLayout Phase.copy (fun _=>.run (.select (.head false))) CopyWord.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j with
    | selected b=>cases b with
      | inl b=>cases b with
        | inl b=>cases b with
          | inl b=>cases b <;> first | rfl | exact (hj .reverseCopy rfl).elim
          | inr b=>cases b <;> rfl
        | inr b=>cases b;rfl
      | inr b=>cases b <;> rfl
    | _=>rfl

theorem selectedRun {K:ℕ} (i:Fin K) (w x target:ℕ) (pre post:List ℕ) (hi:pre.length=i.val)
    (hx:x<2^w) (hd:∀y∈pre++post,0<y ∧ y<2^w) (hprod:x*(pre++post).prod<2^w):
    let ds:=pre++target::post
    ∃n≤3*(MultiplierProduct.wire w ds).length+pre.length+5+
      (pre++post).length*(20*w^2+21*w+9)+2*w+7,Ticks (TM2.step (machine i)) n
      (cfg (some (.run (.select (.head false)))) none (bits w x) (MultiplierProduct.wire w ds) (List.replicate i.val false)
        (bits w x).reverse [] [])
      (cfg (some (.move .move)) none (bits w x) (MultiplierProduct.wire w ds) [] []
        (bits w (x*(pre++post).prod)).reverse []):=by
  intro ds
  obtain ⟨n,hn,h⟩:=SelectedMultiplier.encoded w x pre post target hx hd hprod
  refine ⟨n,hn,?_⟩
  apply liftExact i runLayout Phase.run (fun _=>.move .move) SelectedMultiplier.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _ = _;rw [List.map_id];rw [←hi];rfl
  · funext k;change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj;cases j with
    | selected b=>exact (hj b rfl).elim
    | _=>rfl

theorem moveRun {K:ℕ} (i:Fin K) (numerator denStream product:List Bool):
    Ticks (TM2.step (machine i)) (product.length+2)
      (cfg (some (.move .move)) none numerator denStream [] [] product [])
      (cfg (some .done) none numerator denStream [] [] [] product.reverse):=by
  have h:=ReverseMove.encoded product [] none
  simp only [List.append_nil] at h
  apply liftExact i moveLayout Phase.move (fun _=>.done) ReverseMove.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j with
    | selected b=>cases b with
      | inl b=>cases b with
        | inr u=>cases u;exact (hj .word rfl).elim
        | inl b=>rfl
      | inr b=>rfl
    | out=>exact (hj .out rfl).elim
    | _=>rfl


theorem encoded_axis {K:ℕ} (i:Fin K) (w x target:ℕ) (pre post:List ℕ) (hi:pre.length=i.val)
    (hx:x<2^w) (hd:∀y∈pre++post,0<y ∧ y<2^w) (hprod:x*(pre++post).prod<2^w):
    let ds:=pre++target::post
    let z:=x*(pre++post).prod
    ∃n≤ i.val+1+(2*w+3)+(3*(MultiplierProduct.wire w ds).length+pre.length+5+
      (pre++post).length*(20*w^2+21*w+9)+2*w+7)+(w+2)+1,
      Ticks (TM2.step (machine i)) n
        (cfg (some (.seed ⟨0,by have:=i.isLt;omega⟩)) none (bits w x) (MultiplierProduct.wire w ds) [] [] [] [])
        (cfg none none (bits w x) (MultiplierProduct.wire w ds) [] [] [] (bits w z)):=by
  intro ds z
  have hK:0<K:=by have:=i.isLt;omega
  have h1:=seedRun i ⟨0,hK⟩ (Nat.zero_le _) (bits w x) (MultiplierProduct.wire w ds) none
  simp only [Nat.sub_zero,List.replicate_zero] at h1
  have h2:=copyRun i (bits w x) (MultiplierProduct.wire w ds) none
  simp only [bits_length] at h2
  obtain ⟨n,hn,h3⟩:=selectedRun i w x target pre post hi hx hd hprod
  have h4:=moveRun i (bits w x) (MultiplierProduct.wire w ds) (bits w z).reverse
  simp only [bits_length,List.length_reverse,List.reverse_reverse] at h4
  have h5:TM2.step (machine i) (cfg (some .done) none (bits w x) (MultiplierProduct.wire w ds) [] [] [] (bits w z))=
    some (cfg none none (bits w x) (MultiplierProduct.wire w ds) [] [] [] (bits w z)):=rfl
  refine ⟨i.val+1+(2*w+3)+n+(w+2)+1,?_,ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) (ticks_one h5)⟩
  change n≤3*(MultiplierProduct.wire w ds).length+pre.length+5+(pre++post).length*(20*w^2+21*w+9)+2*w+7 at hn
  omega

end SharpSparseBases.Algorithm.Binary.AxisSelectedWeight
