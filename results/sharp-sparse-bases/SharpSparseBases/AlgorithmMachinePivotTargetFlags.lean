module
public import SharpSparseBases.AlgorithmMachineLookup
public import SharpSparseBases.AlgorithmMachineCopyWord
public import SharpSparseBases.AlgorithmMachineFieldParse
public import SharpSparseBases.AlgorithmMachinePivotFilterMarks
public import SharpSparseBases.AlgorithmMachineBitmap
import Mathlib.Tactic
/-! Actual extraction of one target's flags from the literal selected
pivot column mark queue. Each raw field is physically parsed, unary
target position copied, and a one-bit RowLookup reads that target. The
word is discarded after the read; the flag list is physically reversed
at termination. Shared raw target position is preserved. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotTargetFlags
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | lookup (b:RowLookup.Bank) | input | parseCount | parseRev | index | copySaved | copyRev | rev | out
deriving DecidableEq, Repr, Fintype
inductive Phase | next | parse (p:FieldParse.Phase) | copy (p:CopyWord.Phase) | width
  | lookup (p:RowLookup.Phase) | flag | clear | reverse | done
deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def parseSlot:FieldParse.Bank→Bank
  | .stream=>.input | .count=>.parseCount | .rev=>.parseRev | .out=>.lookup .data
def parseLayout:Layout FieldParse.Alphabet Alphabet:=
  ⟨⟨parseSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def copySlot:CopyWord.Bank→Bank
  | .source=>.index | .saved=>.copySaved | .reverseCopy=>.copyRev | .forwardCopy=>.lookup .skip
def copyLayout:Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def lookupLayout:Layout RowLookup.Alphabet Alphabet:=
  ⟨⟨Bank.lookup,fun _ _ h=>Bank.lookup.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .next=>.pop .input (fun _ b=>b) (.branch (fun b=>b.getD false) (.goto fun _=>.parse (.length false)) (.goto fun _=>.reverse))
  | .parse p=>relocate parseLayout Phase.parse (fun _=>.copy (.read false)) (FieldParse.machine p)
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.width) (CopyWord.machine p)
  | .width=>.push (.lookup .width) (fun _=>false) (.goto fun _=>.lookup .seek)
  | .lookup p=>relocate lookupLayout Phase.lookup (fun _=>.flag) (RowLookup.machine p)
  | .flag=>.pop (.lookup .out) (fun _ b=>b) (.push .rev (fun b=>b.getD false) (.goto fun _=>.clear))
  | .clear=>.pop (.lookup .data) (fun _ b=>b) (.branch Option.isSome (.goto fun _=>.clear) (.goto fun _=>.next))
  | .reverse=>.pop .rev (fun _ b=>b) (.branch Option.isSome (.push .out (fun b=>b.getD false) (.goto fun _=>.reverse)) (.goto fun _=>.done))
  | .done=>.halt
def owners (input index data skip width bit rev out:List Bool):Bank→List Bool
  | .input=>input | .index=>index | .lookup b=>RowLookup.owners data skip width [] [] bit b
  | .rev=>rev | .out=>out | _=>[]
def cfg (q:Option Phase) (v:Register) (input index data skip width bit rev out:List Bool):Cfg:=
  ⟨q,v,owners input index data skip width bit rev out⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | parse p=>rw [machine,relocate_calls];exact (FieldParse.stack_calls p).trans (by decide)
  | copy p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | lookup p=>rw [machine,relocate_calls];exact RowLookup.stack_calls p
  | _=>decide

theorem liftExact {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:K=>Bool) P Register} {v:Register} {s:K→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step machine) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code h ha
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
theorem nextStep (input index rev:List Bool) (v:Register):
    TM2.step machine (cfg (some .next) v (true::input) index [] [] [] [] rev [])=
      some (cfg (some (.parse (.length false))) (some true) input index [] [] [] [] rev []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext b;cases b with
  | lookup k=>cases k <;> rfl
  | _=>rfl

theorem parseRun (word tail index rev:List Bool):
    Ticks (TM2.step machine) (4*word.length+4)
      (cfg (some (.parse (.length false))) (some true) (FieldParse.wire word++tail) index [] [] [] [] rev [])
      (cfg (some (.copy (.read false))) none tail index word [] [] [] rev []):=by
  apply liftExact parseLayout Phase.parse (fun _=>.copy (.read false)) FieldParse.machine (fun _=>rfl) (FieldParse.encoded_forward_field word tail (some true))
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj;cases j with
    | input=>exact (hj .stream rfl).elim
    | lookup b=>cases b <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl

theorem copyRun (word tail index rev:List Bool):
    Ticks (TM2.step machine) (3*index.length+4)
      (cfg (some (.copy (.read false))) none tail index word [] [] [] rev [])
      (cfg (some .width) none tail index word index [] [] rev []):=by
  apply liftExact copyLayout Phase.copy (fun _=>.width) CopyWord.machine (fun _=>rfl) (CopyWord.encoded_forward_copy index none)
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj;cases j with
    | lookup b=>cases b <;> first | rfl | exact (hj .forwardCopy rfl).elim
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem widthStep (word tail index rev:List Bool):
    TM2.step machine (cfg (some .width) none tail index word index [] [] rev [])=
      some (cfg (some (.lookup .seek)) none tail index word index [false] [] rev []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update,RowLookup.owners]
  funext b;cases b with
  | lookup k=>cases k <;> rfl
  | _=>rfl

theorem lookupRun (pre suf input rev:List Bool) (bit:Bool):
    let index:=RowLookup.tokens pre.length
    let word:=pre++[bit]++suf
    Ticks (TM2.step machine) (2*pre.length+8)
      (cfg (some (.lookup .seek)) none input index word index [false] [] rev [])
      (cfg (some .flag) none input index word [] [] [bit] rev []):=by
  intro index word
  have h:=RowLookup.lookup_run pre [bit] suf
  simp only [List.length_cons,List.length_nil] at h
  apply liftExact lookupLayout Phase.lookup (fun _=>.flag) RowLookup.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj;cases j with | lookup b=>exact (hj b rfl).elim | _=>rfl

set_option linter.unusedSimpArgs false in
theorem flagStep (word tail index rev:List Bool) (bit:Bool):
    TM2.step machine (cfg (some .flag) none tail index word [] [] [bit] rev [])=
      some (cfg (some .clear) (some bit) tail index word [] [] [] (bit::rev) []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,RowLookup.owners,Function.update]
  funext b;cases b with
  | lookup k=>cases k <;> rfl
  | _=>rfl

set_option linter.unusedSimpArgs false in
theorem clearRun (word tail index rev:List Bool) (v:Register):
    Ticks (TM2.step machine) (word.length+1)
      (cfg (some .clear) v tail index word [] [] [] rev [])
      (cfg (some .next) none tail index [] [] [] [] rev []):=by
  induction word generalizing v with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,RowLookup.owners]
  | cons x word ih=>
    have h:TM2.step machine (cfg (some .clear) v tail index (x::word) [] [] [] rev [])=
      some (cfg (some .clear) (some x) tail index word [] [] [] rev []):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,RowLookup.owners,Function.update]
      funext b;cases b with
      | lookup k=>cases k <;> rfl
      | _=>rfl
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one h) (ih (some x))

theorem oneWord (word tail rev:List Bool) (j:ℕ) (hj:j<word.length) (v:Register):
    let index:=RowLookup.tokens j
    let bit:=word[j]?.getD false
    Ticks (TM2.step machine) (5*word.length+5*j+20)
      (cfg (some .next) v (true::FieldParse.wire word++tail) index [] [] [] [] rev [])
      (cfg (some .next) none tail index [] [] [] [] (bit::rev) []):=by
  intro index bit
  let pre:=word.take j
  let suf:=word.drop (j+1)
  have hpre:pre.length=j:=by simp [pre,Nat.min_eq_left hj.le]
  have hword:word=pre++[bit]++suf:=by
    have H:=List.take_append_drop j word
    rw [List.drop_eq_getElem_cons hj] at H
    simp [pre,suf,bit,List.getElem?_eq_getElem hj]
  have h1:=ticks_one (nextStep (FieldParse.wire word++tail) index rev v)
  have h2:=parseRun word tail index rev
  have h3:=copyRun word tail index rev
  have h4:=ticks_one (widthStep word tail index rev)
  have h5:=lookupRun pre suf tail rev bit
  rw [←hword,hpre] at h5
  have h6:=ticks_one (flagStep word tail index rev bit)
  have h7:=clearRun word tail index (bit::rev) (some bit)
  have H:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6) h7
  have hidx:index.length=j:=by simp [index,RowLookup.tokens]
  rw [hidx] at H
  have ht:5*word.length+5*j+20=1+(4*word.length+4)+(3*j+4)+1+(2*j+8)+1+(word.length+1):=by omega
  rw [ht]
  simpa only [List.cons_append] using H

def targetFlags (j:ℕ) (ws:List (List Bool)):List Bool:=ws.map fun w=>w[j]?.getD false

theorem collect (ws:List (List Bool)) (j U:ℕ) (rev:List Bool) (v:Register)
    (h:∀w∈ws,j<w.length ∧ w.length≤U):
    ∃n≤ws.length*(5*U+5*j+20)+1,Ticks (TM2.step machine) n
      (cfg (some .next) v (TrialList.queueWire ws) (RowLookup.tokens j) [] [] [] [] rev [])
      (cfg (some .reverse) (some false) [] (RowLookup.tokens j) [] [] [] [] ((targetFlags j ws).reverse++rev) []):=by
  induction ws generalizing rev v with
  | nil=>
    have h1:TM2.step machine (cfg (some .next) v [false] (RowLookup.tokens j) [] [] [] [] rev [])=
       some (cfg (some .reverse) (some false) [] (RowLookup.tokens j) [] [] [] [] rev []):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners]
      funext k;cases k with | lookup b=>cases b <;> rfl | _=>rfl
    exact ⟨1,by simp,by simpa [TrialList.queueWire,targetFlags] using ticks_one h1⟩
  | cons w ws ih=>
    have hj:=h w (by simp)
    have h1:=oneWord w (TrialList.queueWire ws) rev j hj.1 v
    obtain ⟨n,hn,h2⟩:=ih (w[j]?.getD false::rev) none (fun q hq=>h q (by simp [hq]))
    have H:=ticks_join h1 h2
    refine ⟨_,?_,by simpa [TrialList.queueWire,targetFlags,List.reverse_cons,List.append_assoc] using H⟩
    rw [List.length_cons,Nat.add_mul,one_mul]
    omega

set_option linter.unusedSimpArgs false in
theorem reverseStep (index rev out:List Bool) (b:Bool) (v:Register):
    TM2.step machine (cfg (some .reverse) v [] index [] [] [] [] (b::rev) out)=
      some (cfg (some .reverse) (some b) [] index [] [] [] [] rev (b::out)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k with | lookup b=>cases b <;> rfl | _=>rfl

theorem reverseRun (index rev out:List Bool) (v:Register):
    Ticks (TM2.step machine) (rev.length+2)
      (cfg (some .reverse) v [] index [] [] [] [] rev out)
      (cfg none none [] index [] [] [] [] [] (rev.reverse++out)):=by
  induction rev generalizing out v with
  | nil=>
    have h1:TM2.step machine (cfg (some .reverse) v [] index [] [] [] [] [] out)=
      some (cfg (some .done) none [] index [] [] [] [] [] out):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners]
    have h2:TM2.step machine (cfg (some .done) none [] index [] [] [] [] [] out)=
      some (cfg none none [] index [] [] [] [] [] out):=rfl
    simpa using ticks_join (ticks_one h1) (ticks_one h2)
  | cons b rev ih=>
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ticks_join (ticks_one (reverseStep index rev out b v)) (ih (b::out) (some b))

theorem encoded_flags (ws:List (List Bool)) (j U:ℕ) (h:∀w∈ws,j<w.length ∧ w.length≤U):
    ∃n≤ws.length*(5*U+5*j+21)+3,Ticks (TM2.step machine) n
      (cfg (some .next) none (TrialList.queueWire ws) (RowLookup.tokens j) [] [] [] [] [] [])
      (cfg none none [] (RowLookup.tokens j) [] [] [] [] [] (targetFlags j ws)):=by
  obtain ⟨n,hn,h1⟩:=collect ws j U [] none h
  simp only [List.append_nil] at h1
  have h2:=reverseRun (RowLookup.tokens j) (targetFlags j ws).reverse [] (some false)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,targetFlags,List.length_map] at h2
  refine ⟨_,?_,ticks_join h1 h2⟩
  rw [show (5*U+5*j+21)=(5*U+5*j+20)+1 by omega,Nat.mul_add,Nat.mul_one]
  omega

theorem bitmap_target {C:ℕ} (ms:List (Finset (Fin C))) (a:Fin C):
    targetFlags a.val (ms.map Bitmap.mask)=ms.map (fun M=>decide (a∈M)):=by
  unfold targetFlags
  rw [List.map_map]
  apply List.map_congr_left
  intro M _
  change (Bitmap.mask M)[a.val]?.getD false=decide (a∈M)
  unfold Bitmap.mask
  rw [List.getElem?_eq_getElem (by simp)]
  simp

theorem encoded_source_flags {C:ℕ} (ms:List (Finset (Fin C))) (a:Fin C):
    ∃n≤ms.length*(5*C+5*a.val+21)+3,Ticks (TM2.step machine) n
      (cfg (some .next) none (TrialList.queueWire (ms.map Bitmap.mask)) (RowLookup.tokens a.val) [] [] [] [] [] [])
      (cfg none none [] (RowLookup.tokens a.val) [] [] [] [] [] (ms.map (fun M=>decide (a∈M)))):=by
  have H:∀w∈ms.map Bitmap.mask,a.val<w.length ∧ w.length≤C:=by
    intro w hw
    obtain ⟨M,_,rfl⟩:=List.mem_map.mp hw
    simp [Bitmap.mask]
  obtain ⟨n,hn,h⟩:=encoded_flags (ms.map Bitmap.mask) a.val C H
  rw [bitmap_target] at h
  exact ⟨n,by simpa using hn,h⟩

end SharpSparseBases.Algorithm.Binary.PivotTargetFlags
