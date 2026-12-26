module
public import SharpSparseBases.AlgorithmMachineReverseFieldQueue
import Mathlib.Tactic
/-! Actual filter of per-column mark records by a physical occupancy
bitmap. Every record is parsed. Only true occupancy records are emitted;
false records are physically drained. Final paid queue reverse restores
original increasing column order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotFilterMarks
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | flags | input | word | parseCount | parseRev | emitCount | emitRev | rev | queue (b:ReverseFieldQueue.Bank)
deriving DecidableEq, Repr, Fintype
inductive Phase | next | marker (keep:Bool) | parse (keep:Bool) (p:FieldParse.Phase)
  | emit (p:FieldEmit.Phase) | prefix | discard | check | reverse (p:ReverseFieldQueue.Phase) | done
deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def parseSlot:FieldParse.Bank→Bank | .stream=>.input | .count=>.parseCount | .rev=>.parseRev | .out=>.word
def parseLayout:Layout FieldParse.Alphabet Alphabet:=
  ⟨⟨parseSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def emitSlot:FieldEmit.Bank→Bank | .word=>.word | .count=>.emitCount | .rev=>.emitRev | .out=>.rev
def emitLayout:Layout FieldEmit.Alphabet Alphabet:=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def queueSlot:ReverseFieldQueue.Bank→Bank | .input=>.rev | b=>.queue b
def queueLayout:Layout ReverseFieldQueue.Alphabet Alphabet:=
  ⟨⟨queueSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .next=>.pop .flags (fun _ b=>b) (.goto fun | some b=>.marker b | none=>.check)
  | .marker b=>.pop .input (fun _ x=>x) (.goto fun _=>.parse b (.length false))
  | .parse b p=>relocate parseLayout (Phase.parse b) (fun _=>if b then .emit .read else .discard) (FieldParse.machine p)
  | .emit p=>relocate emitLayout Phase.emit (fun _=>.prefix) (FieldEmit.machine p)
  | .prefix=>.push .rev (fun _=>true) (.goto fun _=>.next)
  | .discard=>.pop .word (fun _ b=>b) (.branch Option.isSome (.goto fun _=>.discard) (.goto fun _=>.next))
  | .check=>.pop .input (fun _ b=>b) (.load (fun _=>none) (.goto fun _=>.reverse .next))
  | .reverse p=>relocate queueLayout Phase.reverse (fun _=>.done) (ReverseFieldQueue.machine p)
  | .done=>.halt
def owners (flags input word rev out:List Bool):Bank→List Bool
  | .flags=>flags | .input=>input | .word=>word | .rev=>rev | .queue .out=>out | _=>[]
def cfg (q:Option Phase) (v:Register) (flags input word rev out:List Bool):Cfg:=⟨q,v,owners flags input word rev out⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | parse b p=>rw [machine,relocate_calls];exact (FieldParse.stack_calls p).trans (by decide)
  | emit p=>rw [machine,relocate_calls];exact FieldEmit.stack_calls p
  | reverse p=>rw [machine,relocate_calls];exact ReverseFieldQueue.stack_calls p
  | marker b=>cases b <;> decide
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
theorem flagStep (b:Bool) (flags input rev:List Bool) (v:Register):
    TM2.step machine (cfg (some .next) v (b::flags) input [] rev [false])=
      some (cfg (some (.marker b)) (some b) flags input [] rev [false]):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> first | rfl | (rename_i b;cases b <;> rfl)
set_option linter.unusedSimpArgs false in
theorem markerStep (b:Bool) (flags input rev:List Bool):
    TM2.step machine (cfg (some (.marker b)) (some b) flags (true::input) [] rev [false])=
      some (cfg (some (.parse b (.length false))) (some true) flags input [] rev [false]):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> first | rfl | (rename_i b;cases b <;> rfl)
theorem parseRun (b:Bool) (flags word tail rev:List Bool):
    Ticks (TM2.step machine) (4*word.length+4)
      (cfg (some (.parse b (.length false))) (some true) flags (FieldParse.wire word++tail) [] rev [false])
      (cfg (some (if b then .emit .read else .discard)) none flags tail word rev [false]):=by
  have h:=FieldParse.encoded_forward_field word tail (some true)
  apply liftExact parseLayout (Phase.parse b) (fun _=>if b then .emit .read else .discard) FieldParse.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with
    | input=>exact (hj .stream rfl).elim
    | word=>exact (hj .out rfl).elim
    | queue b=>cases b <;> rfl
    | _=>rfl
theorem emitRun (flags word tail rev:List Bool):
    Ticks (TM2.step machine) (3*word.length+6)
      (cfg (some (.emit .read)) none flags tail word rev [false])
      (cfg (some .next) none flags tail [] (true::FieldParse.wire word++rev) [false]):=by
  have h:Ticks (TM2.step machine) (3*word.length+5)
    (cfg (some (.emit .read)) none flags tail word rev [false])
    (cfg (some .prefix) none flags tail [] (FieldParse.wire word++rev) [false]):=by
    apply liftExact emitLayout Phase.emit (fun _=>.prefix) FieldEmit.machine (fun _=>rfl) (FieldEmit.encoded_field word rev none)
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
    · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
    · intro j hj;cases j with
      | word=>exact (hj .word rfl).elim
      | rev=>exact (hj .out rfl).elim
      | queue b=>cases b <;> rfl
      | _=>rfl
  have h2:TM2.step machine (cfg (some .prefix) none flags tail [] (FieldParse.wire word++rev) [false])=
    some (cfg (some .next) none flags tail [] (true::FieldParse.wire word++rev) [false]):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners];funext k;cases k <;> first | rfl | (rename_i b;cases b <;> rfl)
  simpa [Nat.add_assoc] using ticks_join h (ticks_one h2)
set_option linter.unusedSimpArgs false in
theorem discardRun (flags tail word rev:List Bool) (v:Register):
    Ticks (TM2.step machine) (word.length+1)
      (cfg (some .discard) v flags tail word rev [false])
      (cfg (some .next) none flags tail [] rev [false]):=by
  induction word generalizing v with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners]
  | cons x word ih=>
    have h:TM2.step machine (cfg (some .discard) v flags tail (x::word) rev [false])=
      some (cfg (some .discard) (some x) flags tail word rev [false]):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update];funext k;cases k <;> first | rfl | (rename_i b;cases b <;> rfl)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one h) (ih (some x))

def select : List Bool→List (List Bool)→List (List Bool)
  | b::bs,w::ws=>if b then w::select bs ws else select bs ws
  | _,_=>[]
theorem select_length (bs:List Bool) (ws:List (List Bool)):(select bs ws).length≤ws.length:=by
  induction bs generalizing ws with
  | nil=>simp [select]
  | cons b bs ih=>cases ws with
    | nil=>simp [select]
    | cons w ws=>cases b <;> simp [select] <;> have:=ih ws <;> omega

theorem collect (flags:List Bool) (ws:List (List Bool)) (rev:List Bool) (U:ℕ) (v:Register)
    (hlen:flags.length=ws.length) (hU:∀w∈ws,w.length≤U):
    ∃n≤ws.length*(7*U+12)+2,Ticks (TM2.step machine) n
      (cfg (some .next) v flags (TrialList.queueWire ws) [] rev [false])
      (cfg (some (.reverse .next)) none [] [] [] ((select flags ws).reverse.flatMap (fun w=>true::FieldParse.wire w)++rev) [false]):=by
  induction ws generalizing flags rev v with
  | nil=>
    have hf:flags=[]:=List.length_eq_zero_iff.mp (by simpa using hlen)
    subst flags
    have h1:TM2.step machine (cfg (some .next) v [] [false] [] rev [false])=
      some (cfg (some .check) none [] [false] [] rev [false]):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners]
    have h2:TM2.step machine (cfg (some .check) none [] [false] [] rev [false])=
      some (cfg (some (.reverse .next)) none [] [] [] rev [false]):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners]
      funext k;cases k <;> first | rfl | (rename_i b;cases b <;> rfl)
    exact ⟨2,by simp,by simpa [select,TrialList.queueWire] using ticks_join (ticks_one h1) (ticks_one h2)⟩
  | cons w ws ih=>
    cases flags with
    | nil=>simp at hlen
    | cons b flags=>
      have hl:flags.length=ws.length:=by simpa using hlen
      have hU':∀a∈ws,a.length≤U:=fun a ha=>hU a (by simp [ha])
      have hw:w.length≤U:=hU w (by simp)
      have h1:=ticks_one (flagStep b flags (true::FieldParse.wire w++TrialList.queueWire ws) rev v)
      have h2:=ticks_one (markerStep b flags (FieldParse.wire w++TrialList.queueWire ws) rev)
      have h3:=parseRun b flags w (TrialList.queueWire ws) rev
      cases b with
      | false=>
        have h4:=discardRun flags (TrialList.queueWire ws) w rev none
        obtain ⟨n,hn,h5⟩:=ih flags rev none hl hU'
        have H:=ticks_join (ticks_join (ticks_join h1 h2) (by simpa using h3)) (ticks_join h4 h5)
        refine ⟨_,?_,by simpa [select,TrialList.queueWire] using H⟩
        rw [List.length_cons,Nat.add_mul,one_mul]
        omega
      | true=>
        have h4:=emitRun flags w (TrialList.queueWire ws) rev
        obtain ⟨n,hn,h5⟩:=ih flags (true::FieldParse.wire w++rev) none hl hU'
        have H:=ticks_join (ticks_join (ticks_join h1 h2) (by simpa using h3)) (ticks_join h4 h5)
        refine ⟨_,?_,by simpa [select,TrialList.queueWire,List.reverse_cons,List.flatMap_append,List.append_assoc] using H⟩
        rw [List.length_cons,Nat.add_mul,one_mul]
        omega

theorem reverseRun (xs:List (List Bool)):
    Ticks (TM2.step machine) ((xs.map (fun w=>7*w.length+11)).sum+2)
      (cfg (some (.reverse .next)) none [] [] [] (TrialList.queueWire xs) [false])
      (cfg (some .done) (some false) [] [] [] [] (TrialList.queueWire xs.reverse)):=by
  apply liftExact queueLayout Phase.reverse (fun _=>.done) ReverseFieldQueue.machine (fun _=>rfl) (ReverseFieldQueue.encoded_reverse xs)
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with
    | rev=>exact (hj .input rfl).elim
    | queue b=>cases b <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl

theorem queueWire_eq (xs:List (List Bool)):
    xs.flatMap (fun w=>true::FieldParse.wire w)++[false]=TrialList.queueWire xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [TrialList.queueWire,List.flatMap_cons,List.append_assoc,ih]

theorem select_subset (flags:List Bool) (ws:List (List Bool)):∀w∈select flags ws,w∈ws:=by
  induction flags generalizing ws with
  | nil=>simp [select]
  | cons b flags ih=>
    cases ws with
    | nil=>simp [select]
    | cons w ws=>
      cases b with
      | false=>intro z hz;exact List.mem_cons_of_mem _ (ih ws z hz)
      | true=>
        intro z hz
        change z∈w::select flags ws at hz
        rw [List.mem_cons] at hz
        exact hz.elim (fun h=>h ▸ List.mem_cons_self) (fun h=>List.mem_cons_of_mem _ (ih ws z h))

theorem encoded_filter (flags:List Bool) (ws:List (List Bool)) (U:ℕ)
    (hlen:flags.length=ws.length) (hU:∀w∈ws,w.length≤U):
    ∃n≤ws.length*(14*U+23)+5,Ticks (TM2.step machine) n
      (cfg (some .next) none flags (TrialList.queueWire ws) [] [false] [false])
      (cfg none (some false) [] [] [] [] (TrialList.queueWire (select flags ws))):=by
  obtain ⟨n,hn,h1⟩:=collect flags ws [false] U none hlen hU
  rw [queueWire_eq] at h1
  have h2:=reverseRun (select flags ws).reverse
  rw [List.reverse_reverse] at h2
  have hL:((select flags ws).reverse.map (fun w=>7*w.length+11)).sum≤ws.length*(7*U+11):=by
    have H:∀w∈(select flags ws).reverse,7*w.length+11≤7*U+11:=by
      intro w hw
      have h:=hU w (select_subset flags ws w (List.mem_reverse.mp hw))
      omega
    calc _≤((select flags ws).reverse.map (fun _=>7*U+11)).sum:=List.sum_le_sum H
         _=(select flags ws).length*(7*U+11):=by simp
         _≤_:=Nat.mul_le_mul_right _ (select_length flags ws)
  have h3:TM2.step machine (cfg (some .done) (some false) [] [] [] [] (TrialList.queueWire (select flags ws)))=
    some (cfg none (some false) [] [] [] [] (TrialList.queueWire (select flags ws))):=rfl
  refine ⟨_,?_,ticks_join (ticks_join h1 h2) (ticks_one h3)⟩
  have H:ws.length*(14*U+23)=ws.length*(7*U+12)+ws.length*(7*U+11):=by ring
  rw [H]
  omega
end SharpSparseBases.Algorithm.Binary.PivotFilterMarks
