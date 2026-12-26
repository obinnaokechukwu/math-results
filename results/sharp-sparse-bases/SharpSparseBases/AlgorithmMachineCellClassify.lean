module
public import SharpSparseBases.AlgorithmMachineTrialEvaluate
public import SharpSparseBases.AlgorithmMachineDyadicLevel
import Mathlib.Tactic
/-! Actual multiplicity-class query for a generated cell mask. Reuse the
complete physical incidence/residual evaluator with constant zero
numerators and denominator one, so the positive record denominator is
literally the actual mark cardinality. Parse that emitted word and
classify its highest bit. Zero-multiplicity cells produce a separate flag
without inventing a denominator. Static incidence/residual data retained. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CellClassify
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | eval (b:TrialEvaluate.Bank) | load (b:BestLoad.Bank)
  | classify (b:DyadicLevel.Bank)
deriving DecidableEq, Repr, Fintype
inductive Phase | eval (p:TrialEvaluate.Phase) | marker | load (p:BestLoad.Phase)
  | classify (p:DyadicLevel.Phase) | clear (payload:Bool) | zero | done
deriving DecidableEq, Repr
instance : Inhabited Phase:=⟨.eval (.copy .incidence (.read false))⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register

def evalLayout:Layout TrialEvaluate.Alphabet Alphabet:=
  ⟨⟨Bank.eval,fun _ _ h=>Bank.eval.inj h⟩,fun _=>Equiv.refl Bool⟩
def recordBank:Bank:=.eval (.build .out)
def loadSlot:BestLoad.Bank→Bank
  | .stream=>recordBank | b=>.load b
set_option linter.unusedTactic false in
def loadLayout:Layout BestLoad.Alphabet Alphabet:=
  ⟨⟨loadSlot,by intro a b h;cases a <;> cases b <;> first | rfl | (cases h <;> rfl)⟩,fun _=>Equiv.refl Bool⟩
def classifySlot:DyadicLevel.Bank→Bank
  | .word=>.load (.record .den) | b=>.classify b
def classifyLayout:Layout DyadicLevel.Alphabet Alphabet:=
  ⟨⟨classifySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def clearBank (payload:Bool):Bank:=.load (.record (if payload then .payload else .num))
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .eval p=>relocate evalLayout Phase.eval (fun _=>.marker) (TrialEvaluate.machine p)
  | .marker=>.pop recordBank (fun _ b=>b) (.goto fun | some true=>.load (.parse .num (.length false)) | _=>.zero)
  | .load p=>relocate loadLayout Phase.load (fun _=>.classify .reverse) (BestLoad.machine p)
  | .classify p=>relocate classifyLayout Phase.classify (fun _=>.clear false) (DyadicLevel.machine p)
  | .clear b=>.pop (clearBank b) (fun _ x=>x) (.branch Option.isSome (go (.clear b)) (go (if b then .done else .clear true)))
  | .zero=>.push (.classify .flag) (fun _=>false) (go .done)
  | .done=>.halt
def owners (box record:List Bool) (static:TrialEvaluate.Field→List Bool) (words:BestLoad.Field→List Bool)
    (flag level:List Bool):Bank→List Bool
  | .eval b=>TrialEvaluate.initialOwners box record static b
  | .load (.record f)=>words f
  | .classify .flag=>flag | .classify .level=>level | _=>[]
def cfg (p:Option Phase) (r:Register) (box record:List Bool) (static:TrialEvaluate.Field→List Bool)
    (words:BestLoad.Field→List Bool) (flag level:List Bool):Cfg:=⟨p,r,owners box record static words flag level⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | eval p=>rw [machine,relocate_calls];exact TrialEvaluate.stack_calls p
  | marker=>decide
  | load p=>rw [machine,relocate_calls];exact (BestLoad.stack_calls p).trans (by decide)
  | classify p=>rw [machine,relocate_calls];exact (DyadicLevel.stack_calls p).trans (by decide)
  | clear b=>cases b <;> decide
  | zero=>decide
  | done=>decide

theorem liftExact {J P:Type} [DecidableEq J]
    (e:Layout (fun _:J=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:J=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:J=>Bool) P Register} {v:Register} {s:J→List Bool}
    (ht:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step machine) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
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

theorem dot_zero (box:List Bool):WeightScan.dot box (List.replicate box.length 0)=0 := by
  induction box with
  | nil=>rfl
  | cons b xs ih=>simp [WeightScan.dot,WeightScan.term,List.replicate_succ] at *;exact ih

def zeroWeights (K:ℕ):List ℕ:=List.replicate K 0

def classRecord (_w:ℕ) (box served:List Bool):BestScan.Record:=
  ⟨0,MaskCount.ones served,Round.payload box served⟩

theorem evalRun (w:ℕ) (box residual:List Bool) (requests:List Recount.Request)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<box.length) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w) :
    let weights:=zeroWeights box.length
    let static:=TrialEvaluate.staticWords w 1 weights requests residual
    let served:=TrialEvaluate.servedMask box residual requests
    ∃n≤TrialEvaluate.clock w 1 box.length weights requests residual,Ticks (TM2.step machine) n
      (cfg (some (.eval (.copy .incidence (.read false)))) none box [] static (fun _=>[]) [] [])
      (cfg (some .marker) none [] (if 0<MaskCount.ones served then true::BestLoad.wire w (classRecord w box served) else [])
        static (fun _=>[]) [] []) := by
  intro weights static served
  have he:box.length=weights.length:=by simp [weights,zeroWeights]
  have hn:WeightScan.dot box weights<2^w:=by rw [show WeightScan.dot box weights=0 from dot_zero box];positivity
  have hd:1<2^w:=by simpa using Nat.pow_lt_pow_right (a:=2) (by decide) hw
  have hlen:served.length=residual.length:=by simp [served,TrialEvaluate.servedMask,List.length_zipWith,hres]
  have hp:1*MaskCount.ones served<2^w:=by simp only [one_mul];exact (MaskCount.ones_le_length served).trans_lt (hlen ▸ hc)
  obtain ⟨n,hn',ht⟩:=TrialEvaluate.encoded_evaluate w 1 box [] residual weights requests ha he hres hn hc hd hp
  have hemit:CandidateBuild.emitted w 1 box served [] weights=(if 0<MaskCount.ones served then true::BestLoad.wire w (classRecord w box served) else []):=by
    simp [CandidateBuild.emitted,classRecord,weights,zeroWeights,dot_zero]
  rw [hemit] at ht
  refine ⟨n,hn',?_⟩
  apply liftExact evalLayout Phase.eval (fun _=>.marker) TrialEvaluate.machine (fun _=>rfl) ht
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _ = _;rw [List.map_id];rfl
  · funext k;change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj
    cases j with
    | eval b=>exact (hj b rfl).elim
    | load b=>cases b <;> rfl
    | classify b=>cases b <;> rfl

set_option linter.unusedSimpArgs false in
theorem markerPositive (record:List Bool) (static:TrialEvaluate.Field→List Bool):
    TM2.step machine (cfg (some .marker) none [] (true::record) static (fun _=>[]) [] [])=
      some (cfg (some (.load (.parse .num (.length false)))) (some true) [] record static (fun _=>[]) [] []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,recordBank,Function.update,TrialEvaluate.initialOwners]
  funext k
  cases k with
  | eval b=>cases b with
    | build b=>cases b <;> rfl
    | _=>rfl
  | load b=>cases b <;> rfl
  | classify b=>cases b <;> rfl

theorem loadRun (w:ℕ) (a:BestLoad.Record) (static:TrialEvaluate.Field→List Bool):
    Ticks (TM2.step machine) (8*w+4*a.payload.length+13)
      (cfg (some (.load (.parse .num (.length false)))) (some true) [] (BestLoad.wire w a) static (fun _=>[]) [] [])
      (cfg (some (.classify .reverse)) none [] [] static (BestLoad.word w a) [] []) := by
  have h:=BestLoad.encoded_load w a [] (some true)
  simp only [List.append_nil] at h
  apply liftExact loadLayout Phase.load (fun _=>.classify .reverse) BestLoad.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k
    cases k with
    | record f=>cases f <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
    | _=>change List.map id _ = _;rw [List.map_id];rfl
  · funext k
    cases k with
    | record f=>cases f <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
    | _=>change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj
    cases j with
    | eval b=>cases b with
      | build b=>cases b <;> first | rfl | exact (hj .stream rfl).elim
      | _=>rfl
    | load b=>cases b with
      | record f=>exact (hj (.record f) rfl).elim
      | _=>rfl
    | classify b=>cases b <;> rfl

theorem classifyRun (w:ℕ) (a:BestLoad.Record) (static:TrialEvaluate.Field→List Bool) (h:a.den<2^w):
    ∃ b v,(b=true↔0<a.den) ∧ (b=true→2^v≤a.den ∧ a.den<2^(v+1)) ∧
      (b=false→a.den=0) ∧ Ticks (TM2.step machine) (2*w+3)
      (cfg (some (.classify .reverse)) none [] [] static (BestLoad.word w a) [] [])
      (cfg (some (.clear false)) none [] [] static (Function.update (BestLoad.word w a) .den []) [b] (List.replicate v true)) := by
  obtain ⟨b,v,hpos,hint,hzero,h⟩:=DyadicLevel.encoded_count_class w a.den h
  refine ⟨b,v,hpos,hint,hzero,?_⟩
  apply liftExact classifyLayout Phase.classify (fun _=>.clear false) DyadicLevel.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | load b=>cases b with
      | record f=>cases f <;> first | rfl | exact (hj .word rfl).elim
      | _=>rfl
    | classify b=>cases b <;> first | rfl | exact (hj .flag rfl).elim | exact (hj .level rfl).elim
    | _=>rfl


def state (p:Option Phase) (r:Register) (s:Bank→List Bool):Cfg:=⟨p,r,s⟩

set_option linter.unusedSimpArgs false in
theorem clearStep (b:Bool) (st:Bank→List Bool) (x:Bool) (word:List Bool) (r:Register):
    TM2.step machine (state (some (.clear b)) r (Function.update st (clearBank b) (x::word)))=
      some (state (some (.clear b)) (some x) (Function.update st (clearBank b) word)) := by
  simp [TM2.step,TM2.stepAux,machine,state,go,Function.update_self,Function.update_idem]

set_option linter.unusedSimpArgs false in
theorem clearEnd (b:Bool) (st:Bank→List Bool) (r:Register):
    TM2.step machine (state (some (.clear b)) r (Function.update st (clearBank b) []))=
      some (state (some (if b then .done else .clear true)) none (Function.update st (clearBank b) [])) := by
  simp [TM2.step,TM2.stepAux,machine,state,go,Function.update_self]

theorem clearRun (b:Bool) (st:Bank→List Bool) (word:List Bool) (r:Register):
    Ticks (TM2.step machine) (word.length+1)
      (state (some (.clear b)) r (Function.update st (clearBank b) word))
      (state (some (if b then .done else .clear true)) none (Function.update st (clearBank b) [])) := by
  induction word generalizing r with
  | nil=>simpa using ticks_one (clearEnd b st r)
  | cons x xs ih=>simpa [Nat.add_assoc,Nat.add_comm] using
      (ticks_join (ticks_one (clearStep b st x xs r)) (ih (some x)))

theorem clearAll (w:ℕ) (a:BestLoad.Record) (static:TrialEvaluate.Field→List Bool) (flag level:List Bool):
    Ticks (TM2.step machine) (w+a.payload.length+2)
      (cfg (some (.clear false)) none [] [] static (Function.update (BestLoad.word w a) .den []) flag level)
      (cfg (some .done) none [] [] static (fun _=>[]) flag level) := by
  let st1:=owners [] [] static (fun f=>if f=.payload then a.payload else []) flag level
  let st2:=owners [] [] static (fun _=>[]) flag level
  have h1:=clearRun false st1 (bits w a.num) none
  have h2:=clearRun true st2 a.payload none
  have he1:Function.update st1 (clearBank false) (bits w a.num)=
      owners [] [] static (Function.update (BestLoad.word w a) .den []) flag level:=by
    funext k
    cases k with
    | load b=>cases b with
      | record f=>cases f <;> rfl
      | _=>rfl
    | classify b=>cases b <;> rfl
    | _=>rfl
  have he2:Function.update st1 (clearBank false) []=st1:=by
    funext k
    cases k with
    | load b=>cases b with
      | record f=>cases f <;> rfl
      | _=>rfl
    | _=>rfl
  have he3:Function.update st2 (clearBank true) a.payload=st1:=by
    funext k
    cases k with
    | load b=>cases b with
      | record f=>cases f <;> rfl
      | _=>rfl
    | classify b=>cases b <;> rfl
    | _=>rfl
  have he4:Function.update st2 (clearBank true) []=st2:=by
    funext k
    cases k with
    | load b=>cases b with
      | record f=>cases f <;> rfl
      | _=>rfl
    | _=>rfl
  rw [he1,he2,bits_length] at h1
  rw [he3,he4] at h2
  have H:=ticks_join h1 h2
  have he:w+1+(a.payload.length+1)=w+a.payload.length+2:=by omega
  rw [he] at H
  exact H

set_option linter.unusedSimpArgs false in
theorem markerZero (static:TrialEvaluate.Field→List Bool):
    TM2.step machine (cfg (some .marker) none [] [] static (fun _=>[]) [] [])=
      some (cfg (some .zero) none [] [] static (fun _=>[]) [] []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,recordBank,Function.update,TrialEvaluate.initialOwners]
set_option linter.unusedSimpArgs false in
theorem zeroStep (static:TrialEvaluate.Field→List Bool):
    TM2.step machine (cfg (some .zero) none [] [] static (fun _=>[]) [] [])=
      some (cfg (some .done) none [] [] static (fun _=>[]) [false] []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k with
  | classify b=>cases b <;> rfl
  | load b=>cases b <;> rfl
  | _=>rfl

def clock (w K:ℕ) (requests:List Recount.Request) (residual:List Bool):ℕ:=
  TrialEvaluate.clock w 1 K (zeroWeights K) requests residual+11*w+5*(2*K+2*residual.length+2)+20

theorem encoded_classify (w:ℕ) (box residual:List Bool) (requests:List Recount.Request)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<box.length) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w) :
    let static:=TrialEvaluate.staticWords w 1 (zeroWeights box.length) requests residual
    let c:=MaskCount.ones (TrialEvaluate.servedMask box residual requests)
    ∃ b v,(b=true↔0<c) ∧ (b=true→2^v≤c ∧ c<2^(v+1)) ∧ (b=false→c=0) ∧ (b=false→v=0) ∧
      ∃n≤clock w box.length requests residual,Ticks (TM2.step machine) n
      (cfg (some (.eval (.copy .incidence (.read false)))) none box [] static (fun _=>[]) [] [])
      (cfg none none [] [] static (fun _=>[]) [b] (List.replicate v true)) := by
  intro static c
  let served:=TrialEvaluate.servedMask box residual requests
  have hlen:served.length=residual.length:=by simp [served,TrialEvaluate.servedMask,List.length_zipWith,hres]
  obtain ⟨n,hn,h1⟩:=evalRun w box residual requests ha hres hw hc
  by_cases hp:0<c
  · have hpos:0<MaskCount.ones served:=hp
    rw [ite_eq_left hpos] at h1
    let a:=classRecord w box served
    have h2:=ticks_one (markerPositive (BestLoad.wire w a) static)
    have h3:=loadRun w a static
    obtain ⟨b,v,hb,hv,hzero,h4⟩:=classifyRun w a static (by
      change MaskCount.ones served<2^w
      exact (MaskCount.ones_le_length served).trans_lt (hlen ▸ hc))
    have h5:=clearAll w a static [b] (List.replicate v true)
    have h6:TM2.step machine (cfg (some .done) none [] [] static (fun _=>[]) [b] (List.replicate v true))=
        some (cfg none none [] [] static (fun _=>[]) [b] (List.replicate v true)):=rfl
    refine ⟨b,v,hb,hv,hzero,?_,_,?_,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) (ticks_one h6)⟩
    · intro hfalse;have htrue:=hb.mpr hpos;rw [hfalse] at htrue;contradiction
    have hl:a.payload.length=2*box.length+2*residual.length+2:=by
      simp [a,classRecord,Round.payload,FieldParse.wire,hlen]
      omega
    unfold clock
    rw [hl]
    omega
  · have hpos:¬0<MaskCount.ones served:=hp
    rw [ite_eq_right hpos] at h1
    have h2:=ticks_one (markerZero static)
    have h3:=ticks_one (zeroStep static)
    have h4:TM2.step machine (cfg (some .done) none [] [] static (fun _=>[]) [false] [])=
        some (cfg none none [] [] static (fun _=>[]) [false] []):=rfl
    refine ⟨false,0,by simp [hp],by simp,fun _=>by omega,fun _=>rfl,n+1+1+1,?_,?_⟩
    · unfold clock;omega
    · simpa using ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one h4)

end SharpSparseBases.Algorithm.Binary.CellClassify
