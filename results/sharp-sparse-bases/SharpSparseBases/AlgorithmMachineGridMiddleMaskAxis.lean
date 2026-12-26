module
public import SharpSparseBases.AlgorithmMachineBooleanExactLink
public import SharpSparseBases.AlgorithmMachinePrefixMaskSource
public import SharpSparseBases.AlgorithmMachineFiniteFanout
public import SharpSparseBases.AlgorithmMachineReverseMove
public import SharpSparseBases.AlgorithmMachineUnaryRecordLookup
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridMiddleMaskAxis
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev CBank:=FiniteFanout.Bank PrefixMask.Bank 2
abbrev Bank:=CBank⊕Bool
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | copy (p:FiniteFanout.Phase 2) | mask (p:PrefixMask.Phase) | reverse (p:ReverseMove.Phase)
 | prepend (p:ReverseMove.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def maskBank:PrefixMask.Bank:=.set .mask
def slots:Fin 2→PrefixMask.Bank:=![.prefixWire,maskBank]
theorem slots_inj:Function.Injective slots:=by decide
def copyLayout:Layout (@FiniteFanout.Alphabet PrefixMask.Bank 2) Alphabet:=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def maskLayout:Layout PrefixMask.Alphabet Alphabet:=
  ⟨⟨fun b=>.inl (.child b),fun _ _ h=>FiniteFanout.Bank.child.inj (Sum.inl.inj h)⟩,fun _=>Equiv.refl Bool⟩
def reverseSlot:ReverseMove.Bank→Bank | .word=>.inl (.child maskBank) | .out=>.inr false
def reverseLayout:Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨reverseSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def prependSlot:ReverseMove.Bank→Bank | .word=>.inr false | .out=>.inr true
def prependLayout:Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨prependSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
 | .copy p=>relocate copyLayout Phase.copy (fun _=>.mask .next) (FiniteFanout.machine slots slots_inj id p)
 | .mask p=>relocate maskLayout Phase.mask (fun _=>.reverse .move) (PrefixMask.machine p)
 | .reverse p=>relocate reverseLayout Phase.reverse (fun _=>.prepend .move) (ReverseMove.machine p)
 | .prepend p=>relocate prependLayout Phase.prepend (fun _=>.done) (ReverseMove.machine p)
 | .done=>.load (fun _=>none) .halt
def source (N:ℕ) (xs:List ℕ):Fin 2→List Bool:=![UnaryRecordLookup.wire xs,List.replicate N false]
def owners (s:PrefixMask.Bank→List Bool) (src:Fin 2→List Bool) (tmp out:List Bool):Bank→List Bool
 | .inl b=>FiniteFanout.owners s src b | .inr false=>tmp | .inr true=>out
def cfg (p:Option Phase) (r:Register) (s:PrefixMask.Bank→List Bool) (src:Fin 2→List Bool) (tmp out:List Bool):Cfg:=⟨p,r,owners s src tmp out⟩
def start:Phase:=.copy (.run (LocalRouteCopy.firstPhase 2))
def input (N:ℕ) (xs:List ℕ) (out:List Bool):Cfg:=cfg (some start) none (fun _=>[]) (source N xs) [] out
def output (N:ℕ) (xs:List ℕ) (mask out:List Bool):Cfg:=cfg none none (fun _=>[]) (source N xs) [] (mask++out)
theorem copy_run (N:ℕ) (xs:List ℕ) (out:List Bool):
    Ticks (TM2.step machine) (LocalRouteCopy.priceFrom id 0 (source N xs)+1)
      (input N xs out) (cfg (some (.mask .next)) none (PrefixMask.input xs N).stk (source N xs) [] out):=by
  let src:=source N xs
  let z:=(PrefixMask.input xs N).stk
  obtain ⟨u,hu,hl,hv,hc,hf,hs,hw⟩:=FiniteFanout.encoded_active slots slots_inj id (fun _=>[]) src (by decide) (fun _=>rfl)
  have he:u.stk=FiniteFanout.owners z src:=by
    funext b;cases b with
    | child b=>
      cases b with
      | prefixWire=>exact hc 0
      | set b=>cases b with
        | mask=>exact hc 1
        | index=>exact hf _ (by intro i;fin_cases i <;> decide)
        | saved=>exact hf _ (by intro i;fin_cases i <;> decide)
    | source i=>exact hs i
    | work=>exact hw
  have hu':u=FiniteFanout.cfg (some .done) none z src:=by
    cases u with
    | mk p r s=>change p=some .done at hl;change r=none at hv;change s=_ at he;subst p;subst r;subst s;rfl
  rw [hu'] at hu
  have hlast:TM2.step (FiniteFanout.machine slots slots_inj id) (FiniteFanout.cfg (some .done) none z src)=
    some (FiniteFanout.cfg none none z src):=rfl
  apply exact_handoff copyLayout Phase.copy (fun _=>.mask .next)
      (FiniteFanout.machine slots slots_inj id) machine (fun _=>rfl) (ticks_join hu (ticks_one hlast))
  · refine ⟨rfl,rfl,?_⟩;funext b;change (FiniteFanout.owners (fun _=>[]) src b).map id=FiniteFanout.owners (fun _=>[]) src b;exact List.map_id _
  · funext b;change (FiniteFanout.owners z src b).map id=_;simp
  · intro b hb;cases b with
    | inl b=>exact False.elim (hb b rfl)
    | inr b=>cases b <;> rfl
theorem mask_run {N:ℕ} (xs:List (Fin N)) (out:List Bool):
    let pre:=xs.map Fin.val
    let mask:=Bitmap.mask xs.toFinset
    Ticks (TM2.step machine) ((pre.map (fun j=>4*j+6)).sum+2)
      (cfg (some (.mask .next)) none (PrefixMask.input pre N).stk (source N pre) [] out)
      (cfg (some (.reverse .move)) (some false) (PrefixMask.output mask).stk (source N pre) [] out):=by
  intro pre mask
  apply exact_handoff maskLayout Phase.mask (fun _=>.reverse .move) PrefixMask.machine machine (fun _=>rfl)
    (PrefixMask.encoded_source xs)
  · refine ⟨rfl,rfl,?_⟩;funext b;change ((PrefixMask.input pre N).stk b).map id=(PrefixMask.input pre N).stk b;exact List.map_id _
  · funext b;change ((PrefixMask.output mask).stk b).map id=(PrefixMask.output mask).stk b;exact List.map_id _
  · intro b hb;cases b with
    | inl b=>cases b with
      | child b=>exact False.elim (hb b rfl)
      | _=>rfl
    | inr b=>cases b <;> rfl
theorem reverse_run (src:Fin 2→List Bool) (mask out:List Bool):
    Ticks (TM2.step machine) (mask.length+2)
      (cfg (some (.reverse .move)) (some false) (PrefixMask.output mask).stk src [] out)
      (cfg (some (.prepend .move)) none (fun _=>[]) src mask.reverse out):=by
  have h:=ReverseMove.encoded mask [] (some false)
  simp only [List.append_nil] at h
  apply exact_handoff reverseLayout Phase.reverse (fun _=>.prepend .move) ReverseMove.machine machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext b
    cases b with
    | word=>change mask.map id=mask;simp
    | out=>rfl
  · funext b;cases b with
    | word=>rfl
    | out=>change mask.reverse.map id=mask.reverse;simp
  · intro b hb
    cases b with
    | inl b=>cases b with
      | child b=>cases b with
        | prefixWire=>rfl
        | set b=>cases b <;> first | rfl | exact False.elim (hb .word rfl)
      | _=>rfl
    | inr b=>cases b <;> first | rfl | exact False.elim (hb .out rfl)
theorem prepend_run (src:Fin 2→List Bool) (mask out:List Bool):
    Ticks (TM2.step machine) (mask.length+2)
      (cfg (some (.prepend .move)) none (fun _=>[]) src mask.reverse out)
      (cfg (some .done) none (fun _=>[]) src [] (mask++out)):=by
  have h:=ReverseMove.encoded mask.reverse out none
  simp only [List.reverse_reverse,List.length_reverse] at h
  apply exact_handoff prependLayout Phase.prepend (fun _=>.done) ReverseMove.machine machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext b
    cases b with
    | word=>change mask.reverse.map id=mask.reverse;exact List.map_id _
    | out=>change out.map id=out;exact List.map_id _
  · funext b;cases b with
    | word=>rfl
    | out=>change (mask++out).map id=mask++out;exact List.map_id _
  · intro b hb;cases b with
    | inl b=>rfl
    | inr b=>cases b <;> first | exact False.elim (hb .word rfl) | exact False.elim (hb .out rfl)
theorem encoded {N:ℕ} (xs:List (Fin N)) (out:List Bool):
    let pre:=xs.map Fin.val
    let mask:=Bitmap.mask xs.toFinset
    Ticks (TM2.step machine)
      (LocalRouteCopy.priceFrom id 0 (source N pre)+1+((pre.map (fun j=>4*j+6)).sum+2)+2*(mask.length+2)+1)
      (input N pre out) (output N pre mask out):=by
  intro pre mask
  have h1:=copy_run N pre out
  have h2:=mask_run xs out
  change Ticks (TM2.step machine) ((pre.map (fun j=>4*j+6)).sum+2) _ _ at h2
  have h3:=reverse_run (source N pre) mask out
  have h4:=prepend_run (source N pre) mask out
  have h5:TM2.step machine (cfg (some .done) none (fun _=>[]) (source N pre) [] (mask++out))=
      some (output N pre mask out):=rfl
  have h:=ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) (ticks_one h5)
  convert h using 1;omega
end SharpSparseBases.Algorithm.Binary.GridMiddleMaskAxis
