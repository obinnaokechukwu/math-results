module
public import SharpSparseBases.AlgorithmMachineLevelMatch
public import SharpSparseBases.AlgorithmMachineFieldParse
public import SharpSparseBases.AlgorithmMachineTrialList
import Mathlib.Tactic
/-! Stable threshold bucket visitation on actual serialized unary row
scores and physical eligibility mask, with a finite quota. One unit
is consumed only for a matching eligible row; one selection bit is
prepended per original row. No source order or scores are assumed beyond
the literal incoming row-score queue which PivotRowLoop produces. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.BucketScan
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | stream | eligible | quota | threshold | level | count | rev | flag | saved | result | dense deriving DecidableEq, Repr, Fintype
inductive Phase | next | parse (p:FieldParse.Phase) | elig | compare (p:LevelMatch.Phase) | choose
  | spend | emit (b:Bool) | done deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.next⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def parseSlot:FieldParse.Bank→Bank | .stream=>.stream | .count=>.count | .rev=>.rev | .out=>.level
def parseLayout:Layout FieldParse.Alphabet Alphabet:=
  ⟨⟨parseSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def compareSlot:LevelMatch.Bank→Bank | .flag=>.flag | .level=>.level | .target=>.threshold | .saved=>.saved | .out=>.result
def compareLayout:Layout LevelMatch.Alphabet Alphabet:=
  ⟨⟨compareSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .next=>.pop .stream (fun _ b=>b) (.goto fun | some true=>.parse (.length false) | _=>.done)
  | .parse p=>relocate parseLayout Phase.parse (fun _=>.elig) (FieldParse.machine p)
  | .elig=>.pop .eligible (fun _ b=>b) (.push .flag (fun b=>b.getD false)
      (.load (fun _=>none) (go (.compare .start))))
  | .compare p=>relocate compareLayout Phase.compare (fun _=>.choose) (LevelMatch.machine p)
  | .choose=>.pop .result (fun _ b=>b) (.branch (·=some true) (go .spend) (go (.emit false)))
  | .spend=>.pop .quota (fun _ b=>b) (.branch Option.isSome (go (.emit true)) (go (.emit false)))
  | .emit b=>.push .dense (fun _=>b) (go .next)
  | .done=>.halt
def tok (n:ℕ):List Bool:=List.replicate n true
def owners (stream eligible dense:List Bool) (quota threshold:ℕ) (level flag result:List Bool):Bank→List Bool
  | .stream=>stream | .eligible=>eligible | .dense=>dense | .quota=>tok quota | .threshold=>tok threshold
  | .level=>level | .flag=>flag | .result=>result | _=>[]
def cfg (p:Option Phase) (v:Register) (stream eligible dense:List Bool) (quota threshold:ℕ) (level flag result:List Bool):Cfg:=
  ⟨p,v,owners stream eligible dense quota threshold level flag result⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | parse p=>rw [machine,relocate_calls];exact (FieldParse.stack_calls p).trans (by decide)
  | compare p=>rw [machine,relocate_calls];exact (LevelMatch.stack_calls p).trans (by decide)
  | emit b=>cases b <;> decide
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
theorem nextStep (stream eligible dense:List Bool) (quota threshold:ℕ) (v:Register):
    TM2.step machine (cfg (some .next) v (true::stream) eligible dense quota threshold [] [] [])=
      some (cfg (some (.parse (.length false))) (some true) stream eligible dense quota threshold [] [] []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl

theorem parseRun (stream eligible dense:List Bool) (quota threshold score:ℕ):
    Ticks (TM2.step machine) (4*score+4)
      (cfg (some (.parse (.length false))) (some true) (FieldParse.wire (tok score)++stream) eligible dense quota threshold [] [] [])
      (cfg (some .elig) none stream eligible dense quota threshold (tok score) [] []):=by
  have h:=FieldParse.encoded_forward_field (tok score) stream (some true)
  simp only [tok,List.length_replicate] at h
  apply liftExact parseLayout Phase.parse (fun _=>.elig) FieldParse.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j <;> first | rfl | exact (hj .stream rfl).elim | exact (hj .out rfl).elim

set_option linter.unusedSimpArgs false in
theorem eligStep (stream eligible dense:List Bool) (quota threshold score:ℕ) (b:Bool):
    TM2.step machine (cfg (some .elig) none stream (b::eligible) dense quota threshold (tok score) [] [])=
      some (cfg (some (.compare .start)) none stream eligible dense quota threshold (tok score) [b] []):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]
  funext k;cases k <;> rfl

theorem compareRun (stream eligible dense:List Bool) (quota threshold score:ℕ) (b:Bool):
    ∃n≤LevelMatch.clock score threshold,Ticks (TM2.step machine) n
      (cfg (some (.compare .start)) none stream eligible dense quota threshold (tok score) [b] [])
      (cfg (some .choose) none stream eligible dense quota threshold [] [] [b&&decide (score=threshold)]):=by
  obtain ⟨n,hn,h⟩:=LevelMatch.encoded_match b score threshold
  refine ⟨n,hn,?_⟩
  apply liftExact compareLayout Phase.compare (fun _=>.choose) LevelMatch.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j <;> first | rfl | exact (hj .level rfl).elim | exact (hj .flag rfl).elim | exact (hj .out rfl).elim

set_option linter.unusedSimpArgs false in
theorem chooseStep (stream eligible dense:List Bool) (quota threshold:ℕ) (b:Bool):
    TM2.step machine (cfg (some .choose) none stream eligible dense quota threshold [] [] [b])=
      some (cfg (some (if b then .spend else .emit false)) (some b) stream eligible dense quota threshold [] [] []):=by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]
  all_goals funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem spendStep (stream eligible dense:List Bool) (quota threshold:ℕ):
    TM2.step machine (cfg (some .spend) (some true) stream eligible dense quota threshold [] [] [])=
      some (cfg (some (.emit (decide (0<quota)))) (if quota=0 then none else some true) stream eligible dense (quota-1) threshold [] [] []):=by
  cases quota <;> simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem emitStep (stream eligible dense:List Bool) (quota threshold:ℕ) (b:Bool) (v:Register):
    TM2.step machine (cfg (some (.emit b)) v stream eligible dense quota threshold [] [] [])=
      some (cfg (some .next) v stream eligible (b::dense) quota threshold [] [] []):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]
  funext k;cases k <;> rfl

def selected (eligible:Bool) (quota threshold score:ℕ):Bool:=eligible&&decide (score=threshold)&&decide (0<quota)
def stageClock (threshold score:ℕ):ℕ:=1+4*score+4+1+LevelMatch.clock score threshold+3
theorem oneRow (stream eligible dense:List Bool) (quota threshold score:ℕ) (b:Bool) (v:Register):
    ∃n≤stageClock threshold score,∃reg,Ticks (TM2.step machine) n
      (cfg (some .next) v (true::FieldParse.wire (tok score)++stream) (b::eligible) dense quota threshold [] [] [])
      (cfg (some .next) reg stream eligible (selected b quota threshold score::dense)
        (quota-(selected b quota threshold score).toNat) threshold [] [] []):=by
  have h1:=ticks_one (nextStep (FieldParse.wire (tok score)++stream) (b::eligible) dense quota threshold v)
  have h2:=parseRun stream (b::eligible) dense quota threshold score
  have h3:=ticks_one (eligStep stream eligible dense quota threshold score b)
  obtain ⟨n,hn,h4⟩:=compareRun stream eligible dense quota threshold score b
  have h5:=ticks_one (chooseStep stream eligible dense quota threshold (b&&decide (score=threshold)))
  by_cases h:(b&&decide (score=threshold))=true
  · rw [h] at h4 h5
    simp only [ite_true] at h5
    have h6:=ticks_one (spendStep stream eligible dense quota threshold)
    have h7:=ticks_one (emitStep stream eligible dense (quota-1) threshold (decide (0<quota)) (if quota=0 then none else some true))
    have hs:selected b quota threshold score=decide (0<quota):=by simp [selected,h]
    have hq:quota-(decide (0<quota)).toNat=quota-1:=by cases quota <;> simp
    rw [hs,hq]
    refine ⟨1+(4*score+4)+1+n+1+1+1,?_,_,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6) h7⟩
    unfold stageClock;omega
  · have hf:(b&&decide (score=threshold))=false:=Bool.eq_false_iff.mpr h
    rw [hf] at h4 h5
    simp only [Bool.false_eq_true,ite_false] at h5
    have h6:=ticks_one (emitStep stream eligible dense quota threshold false (some false))
    have hs:selected b quota threshold score=false:=by simp [selected,hf]
    simp only [hs,Bool.toNat_false,Nat.sub_zero]
    refine ⟨1+(4*score+4)+1+n+1+1,?_,_,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6⟩
    unfold stageClock;omega


def scan (threshold:ℕ):List ℕ→List Bool→ℕ→List Bool→ℕ×List Bool
  | score::ss,b::bs,quota,dense=>
    let hit:=selected b quota threshold score
    scan threshold ss bs (quota-hit.toNat) (hit::dense)
  | _,_,quota,dense=>(quota,dense)

theorem scanRun (threshold B:ℕ) (scores:List ℕ) (eligible dense:List Bool) (quota:ℕ)
    (hlen:scores.length=eligible.length) (hB:∀score∈scores,score≤B) (v:Register):
    ∃n≤scores.length*stageClock threshold B,∃reg,
      Ticks (TM2.step machine) n
        (cfg (some .next) v (TrialList.queueWire (scores.map tok)) eligible dense quota threshold [] [] [])
        (cfg (some .next) reg [false] [] (scan threshold scores eligible quota dense).2
          (scan threshold scores eligible quota dense).1 threshold [] [] []):=by
  induction scores generalizing eligible dense quota v with
  | nil=>have he:eligible=[]:=List.length_eq_zero_iff.mp hlen.symm;subst eligible
         exact ⟨0,by simp,v,.nil _⟩
  | cons score ss ih=>
    cases eligible with
    | nil=>simp at hlen
    | cons b bs=>
      have hlen':ss.length=bs.length:=by simpa using hlen
      obtain ⟨n,hn,reg,h1⟩:=oneRow (TrialList.queueWire (ss.map tok)) bs dense quota threshold score b v
      obtain ⟨m,hm,reg',h2⟩:=ih bs (selected b quota threshold score::dense) (quota-(selected b quota threshold score).toNat)
        hlen' (fun s hs=>hB s (by simp [hs])) reg
      refine ⟨n+m,?_,reg',ticks_join h1 h2⟩
      have hscore:=hB score (by simp)
      have H:stageClock threshold score≤stageClock threshold B:=by unfold stageClock LevelMatch.clock;omega
      simp only [List.length_cons,Nat.add_mul,one_mul]
      omega

set_option linter.unusedSimpArgs false in
theorem endStep (dense:List Bool) (quota threshold:ℕ) (v:Register):
    TM2.step machine (cfg (some .next) v [false] [] dense quota threshold [] [] [])=
      some (cfg (some .done) (some false) [] [] dense quota threshold [] [] []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl

theorem encoded_bucket (threshold B:ℕ) (scores:List ℕ) (eligible:List Bool) (quota:ℕ)
    (hlen:scores.length=eligible.length) (hB:∀score∈scores,score≤B):
    ∃n≤scores.length*stageClock threshold B+2,Ticks (TM2.step machine) n
      (cfg (some .next) none (TrialList.queueWire (scores.map tok)) eligible [] quota threshold [] [] [])
      (cfg none (some false) [] [] (scan threshold scores eligible quota []).2
        (scan threshold scores eligible quota []).1 threshold [] [] []):=by
  obtain ⟨n,hn,reg,h1⟩:=scanRun threshold B scores eligible [] quota hlen hB none
  have h2:=ticks_one (endStep (scan threshold scores eligible quota []).2 (scan threshold scores eligible quota []).1 threshold reg)
  have h3:TM2.step machine (cfg (some .done) (some false) [] [] (scan threshold scores eligible quota []).2
      (scan threshold scores eligible quota []).1 threshold [] [] [])=
    some (cfg none (some false) [] [] (scan threshold scores eligible quota []).2
      (scan threshold scores eligible quota []).1 threshold [] [] []):=rfl
  exact ⟨n+2,by omega,by simpa [Nat.add_assoc] using ticks_join (ticks_join h1 h2) (ticks_one h3)⟩


theorem scan_length (threshold:ℕ) (scores:List ℕ) (eligible dense:List Bool) (quota:ℕ)
    (h:scores.length=eligible.length):
    (scan threshold scores eligible quota dense).2.length=scores.length+dense.length:=by
  induction scores generalizing eligible dense quota with
  | nil=>cases eligible <;> simp_all [scan]
  | cons score ss ih=>cases eligible with
    | nil=>simp at h
    | cons b bs=>
      rw [scan,ih bs (selected b quota threshold score::dense) (quota-(selected b quota threshold score).toNat) (by simpa using h)]
      simp
      omega

end SharpSparseBases.Algorithm.Binary.BucketScan
