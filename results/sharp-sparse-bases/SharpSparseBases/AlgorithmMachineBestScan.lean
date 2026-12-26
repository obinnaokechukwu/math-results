module
public import SharpSparseBases.AlgorithmMachineBestLoad
public import SharpSparseBases.AlgorithmMachineChooseField
public import SharpSparseBases.AlgorithmMachineRatioPreserve

/-! Actual reusable minimum-ratio scan controller. The next record is
read from a serial stream, not supplied as a precomputed best candidate.
Each cross-product comparison preserves the two ratio records; the
decision is used to update three physical record fields and drain the
discarded record. Initial and final records have explicit tape ownership. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.BestScan
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
abbrev Field:=BestLoad.Field
abbrev Record:=BestLoad.Record

inductive Bank | stream | count | parseScratch | record (fresh:Bool) (f:Field)
  | ratioScratch (b:RatioPreserve.Bank) | flag | rev | buffer | saved | chooseScratch
deriving DecidableEq, Repr, Fintype
inductive Phase
  | next (hasBest:Bool) | load (fresh:Bool) (p:BestLoad.Phase)
  | ratio (p:RatioPreserve.Phase) | decideKeep | clearFactor (side keep:Bool)
  | flag (f:Field) (keep:Bool) | choose (f:Field) (keep:Bool) (p:ChooseField.Phase)
  | done | error
deriving DecidableEq, Repr
instance : Inhabited Phase:=⟨.next false⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def loadSlot (fresh:Bool):BestLoad.Bank→Bank
  | .stream=>.stream | .count=>.count | .scratch=>.parseScratch | .record f=>.record fresh f
def loadLayout (fresh:Bool):Layout BestLoad.Alphabet Alphabet :=
  ⟨⟨loadSlot fresh,by intro i j h;cases i <;> cases j <;> cases h <;> rfl⟩,fun _=>Equiv.refl Bool⟩
def ratioSlot : RatioPreserve.Bank→Bank
  | .arg .a=>.record false .num
  | .arg .b=>.record false .den
  | .arg .c=>.record true .num
  | .arg .d=>.record true .den
  | b=>.ratioScratch b
def ratioLayout : Layout RatioPreserve.Alphabet Alphabet :=
  ⟨⟨ratioSlot,by
    intro i j h
    cases i <;> cases j <;> first | rfl | cases h | (rename_i u v; cases u <;> cases v <;> first | rfl | cases h) | (rename_i u;cases u <;> cases h)
    rfl⟩,fun _=>Equiv.refl Bool⟩
def chooseSlot (f:Field):ChooseField.Bank→Bank
  | .old=>.record false f | .fresh=>.record true f | .flag=>.flag | .rev=>.rev
  | .buffer=>.buffer | .saved=>.saved | .scratch=>.chooseScratch
def chooseLayout (f:Field):Layout ChooseField.Alphabet Alphabet :=
  ⟨⟨chooseSlot f,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def chooseNext (f:Field) (keep:Bool) (_:Register):Phase :=
  match f with | .num=>.flag .den keep | .den=>.flag .payload keep | .payload=>.next true

def factorBank (side:Bool):Bank := .ratioScratch (.ratio (.mul side .factor))
def flagBank : Bank := .ratioScratch (.ratio .out)
def go (p:Phase):Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .next hasBest=>.pop .stream (fun _ b=>b) (.goto fun
      | some true=>.load hasBest (.parse .num (.length false))
      | some false=>.done | none=>.error)
  | .load fresh p=>relocate (loadLayout fresh) (Phase.load fresh)
      (fun _=>if fresh then .ratio (.copy .a (.read true)) else .next true) (BestLoad.machine p)
  | .ratio p=>relocate ratioLayout Phase.ratio (fun _=>.decideKeep) (RatioPreserve.machine p)
  | .decideKeep=>.pop flagBank (fun _ b=>b) (.goto fun | none=>.error | some b=>.clearFactor false b)
  | .clearFactor side keep=>.pop (factorBank side) (fun _ b=>b) (.branch Option.isSome
      (go (.clearFactor side keep)) (go (if side then .flag .num keep else .clearFactor true keep)))
  | .flag f keep=>.push .flag (fun _=>keep) (go (.choose f keep (.choose .choose)))
  | .choose f keep p=>relocate (chooseLayout f) (Phase.choose f keep) (chooseNext f keep) (ChooseField.machine p)
  | .done|.error=>.halt

def state (p:Option Phase) (r:Register) (s:∀ k:Bank,List (Alphabet k)):Cfg:=⟨p,r,s⟩

def clean (stream:List Bool) (old fresh:Field→List Bool):∀k:Bank,List (Alphabet k)
  | .stream=>stream | .record false f=>old f | .record true f=>fresh f | _=>[]

def postRatio (w:ℕ) (a b:Record) (tail:List Bool):∀k:Bank,List (Alphabet k)
  | .ratioScratch (.ratio j)=>RatioCompare.terminalOwners w a.num a.den b.num b.den (decide (a.num*b.den≤b.num*a.den)) j
  | k=>clean tail (BestLoad.word w a) (BestLoad.word w b) k

def postDecision (w:ℕ) (a b:Record) (tail:List Bool):∀k:Bank,List (Alphabet k) :=
  Function.update (postRatio w a b tail) flagBank []

theorem stack_calls (p:Phase):stackCalls (machine p)≤3 := by
  cases p with
  | next b=>cases b <;> decide
  | load b p=>rw [machine,relocate_calls];exact (BestLoad.stack_calls p).trans (by decide)
  | ratio p=>rw [machine,relocate_calls];exact RatioPreserve.stack_calls p
  | decideKeep=>decide
  | clearFactor side keep=>cases side <;> cases keep <;> decide
  | flag f keep=>cases f <;> cases keep <;> decide
  | choose f keep p=>rw [machine,relocate_calls];exact ChooseField.stack_calls p
  | done=>decide
  | error=>decide

set_option linter.unusedSimpArgs false in
private theorem nextStep (fresh:Bool) (stream:List Bool) (old new:Field→List Bool) (r:Register) :
    TM2.step machine (state (some (.next fresh)) r (clean (true::stream) old new))=
      some (state (some (.load fresh (.parse .num (.length false)))) (some true) (clean stream old new)) := by
  cases fresh <;> simp [TM2.step,TM2.stepAux,machine,state,clean,Function.update]
  all_goals funext k; cases k with
    | record side f=>cases side <;> rfl
    | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem nextEnd (old fresh:Field→List Bool) (r:Register) :
    TM2.step machine (state (some (.next true)) r (clean [false] old fresh))=
      some (state (some .done) (some false) (clean [] old fresh)) := by
  simp [TM2.step,TM2.stepAux,machine,state,clean,Function.update]
  funext k;cases k with
  | record side f=>cases side <;> rfl
  | _=>rfl

private theorem haltStep (old fresh:Field→List Bool) :
    TM2.step machine (state (some .done) (some false) (clean [] old fresh))=
      some (state none (some false) (clean [] old fresh)) := rfl

theorem load_old (w:ℕ) (a:Record) (tail:List Bool) (r:Register) :
    Ticks (TM2.step machine) (8*w+4*a.payload.length+14)
      (state (some (.next false)) r (clean (true::(BestLoad.wire w a++tail)) (fun _=>[]) (fun _=>[])))
      (state (some (.next true)) none (clean tail (BestLoad.word w a) (fun _=>[]))) := by
  have h1:=ticks_one (nextStep false (BestLoad.wire w a++tail) (fun _=>[]) (fun _=>[]) r)
  have hl:=BestLoad.encoded_load w a tail (some true)
  have rel:Related (loadLayout false) (Phase.load false)
      (fun _=>if false then .ratio (.copy .a (.read true)) else .next true)
      (BestLoad.cfg (some (.parse .num (.length false))) (some true) (BestLoad.wire w a++tail) [] [] (fun _=>[]))
      (state (some (.load false (.parse .num (.length false)))) (some true) (clean (BestLoad.wire w a++tail) (fun _=>[]) (fun _=>[]))) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,loadLayout,loadSlot,BestLoad.cfg,BestLoad.owners,state,clean]
  obtain ⟨t,ht,hv,hf⟩:=halt_to_next (loadLayout false) (Phase.load false)
    (fun _=>if false then .ratio (.copy .a (.read true)) else .next true) BestLoad.machine machine (fun _=>rfl) hl rel
  have he:t=clean tail (BestLoad.word w a) (fun _=>[]) := by
    funext k
    cases k with
    | stream=>have hh:=congrFun hv BestLoad.Bank.stream;simpa [project,loadLayout,loadSlot,BestLoad.owners,clean] using hh
    | count=>have hh:=congrFun hv BestLoad.Bank.count;simpa [project,loadLayout,loadSlot,BestLoad.owners,clean] using hh
    | parseScratch=>have hh:=congrFun hv BestLoad.Bank.scratch;simpa [project,loadLayout,loadSlot,BestLoad.owners,clean] using hh
    | record side f=>
      cases side
      · have hh:=congrFun hv (BestLoad.Bank.record f)
        simpa [project,loadLayout,loadSlot,BestLoad.owners,clean] using hh
      · exact hf _ (by intro j;cases j <;> simp [loadLayout,loadSlot])
    | _=>exact hf _ (by intro j;cases j <;> simp [loadLayout,loadSlot])
  rw [he] at ht
  have hall:=ticks_join h1 ht
  rw [show 8*w+4*a.payload.length+14=1+(8*w+4*a.payload.length+13) by omega]
  exact hall

theorem load_fresh (w:ℕ) (a b:Record) (tail:List Bool) (r:Register) :
    Ticks (TM2.step machine) (8*w+4*b.payload.length+14)
      (state (some (.next true)) r (clean (true::(BestLoad.wire w b++tail)) (BestLoad.word w a) (fun _=>[])))
      (state (some (.ratio (.copy .a (.read true)))) none (clean tail (BestLoad.word w a) (BestLoad.word w b))) := by
  have h1:=ticks_one (nextStep true (BestLoad.wire w b++tail) (BestLoad.word w a) (fun _=>[]) r)
  have hl:=BestLoad.encoded_load w b tail (some true)
  have rel:Related (loadLayout true) (Phase.load true)
      (fun _=>if true then .ratio (.copy .a (.read true)) else .next true)
      (BestLoad.cfg (some (.parse .num (.length false))) (some true) (BestLoad.wire w b++tail) [] [] (fun _=>[]))
      (state (some (.load true (.parse .num (.length false)))) (some true) (clean (BestLoad.wire w b++tail) (BestLoad.word w a) (fun _=>[]))) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,loadLayout,loadSlot,BestLoad.cfg,BestLoad.owners,state,clean]
  obtain ⟨t,ht,hv,hf⟩:=halt_to_next (loadLayout true) (Phase.load true)
    (fun _=>if true then .ratio (.copy .a (.read true)) else .next true) BestLoad.machine machine (fun _=>rfl) hl rel
  have he:t=clean tail (BestLoad.word w a) (BestLoad.word w b) := by
    funext k
    cases k with
    | stream=>have hh:=congrFun hv BestLoad.Bank.stream;simpa [project,loadLayout,loadSlot,BestLoad.owners,clean] using hh
    | count=>have hh:=congrFun hv BestLoad.Bank.count;simpa [project,loadLayout,loadSlot,BestLoad.owners,clean] using hh
    | parseScratch=>have hh:=congrFun hv BestLoad.Bank.scratch;simpa [project,loadLayout,loadSlot,BestLoad.owners,clean] using hh
    | record side f=>
      cases side
      · exact hf _ (by intro j;cases j <;> simp [loadLayout,loadSlot])
      · have hh:=congrFun hv (BestLoad.Bank.record f)
        simpa [project,loadLayout,loadSlot,BestLoad.owners,clean] using hh
    | _=>exact hf _ (by intro j;cases j <;> simp [loadLayout,loadSlot])
  rw [he] at ht
  have hall:=ticks_join h1 ht
  rw [show 8*w+4*b.payload.length+14=1+(8*w+4*b.payload.length+13) by omega]
  exact hall


theorem ratio_stage (w:ℕ) (a b:Record) (tail:List Bool)
    (ha:a.num<2^w) (hb:a.den<2^w) (hc:b.num<2^w) (hd:b.den<2^w)
    (had:a.num*b.den<2^w) (hcb:b.num*a.den<2^w) :
    ∃ n≤40*w^2+52*w+32,Ticks (TM2.step machine) n
      (state (some (.ratio (.copy .a (.read true)))) none (clean tail (BestLoad.word w a) (BestLoad.word w b)))
      (state (some .decideKeep) none (postRatio w a b tail)) := by
  obtain ⟨n,hn,hr⟩:=RatioPreserve.encoded_preserved_ratio w a.num a.den b.num b.den ha hb hc hd had hcb
  have rel:Related ratioLayout Phase.ratio (fun _=>.decideKeep)
      (RatioPreserve.input w a.num a.den b.num b.den)
      (state (some (.ratio (.copy .a (.read true)))) none (clean tail (BestLoad.word w a) (BestLoad.word w b))) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | arg o=>cases o <;> simp [project,ratioLayout,ratioSlot,RatioPreserve.input,RatioPreserve.state,RatioPreserve.owners,state,clean,BestLoad.word]
    | _=>simp [project,ratioLayout,ratioSlot,RatioPreserve.input,RatioPreserve.state,RatioPreserve.owners,state,clean]
  obtain ⟨t,ht,hv,hf⟩:=halt_to_next ratioLayout Phase.ratio (fun _=>.decideKeep)
    RatioPreserve.machine machine (fun _=>rfl) hr rel
  have he:t=postRatio w a b tail := by
    funext k
    cases k with
    | record fresh f=>
      cases fresh <;> cases f with
      | num=>
        first
        | have hh:=congrFun hv (RatioPreserve.Bank.arg .a);simpa [project,ratioLayout,ratioSlot,RatioPreserve.owners,postRatio,clean,BestLoad.word] using hh
        | have hh:=congrFun hv (RatioPreserve.Bank.arg .c);simpa [project,ratioLayout,ratioSlot,RatioPreserve.owners,postRatio,clean,BestLoad.word] using hh
      | den=>
        first
        | have hh:=congrFun hv (RatioPreserve.Bank.arg .b);simpa [project,ratioLayout,ratioSlot,RatioPreserve.owners,postRatio,clean,BestLoad.word] using hh
        | have hh:=congrFun hv (RatioPreserve.Bank.arg .d);simpa [project,ratioLayout,ratioSlot,RatioPreserve.owners,postRatio,clean,BestLoad.word] using hh
      | payload=>exact hf _ (by intro j;cases j with | arg o=>cases o <;> simp [ratioLayout,ratioSlot] | _=>simp [ratioLayout,ratioSlot])
    | ratioScratch k=>
      cases k with
      | arg o=>exact hf _ (by intro j;cases j with | arg v=>cases v <;> cases o <;> simp [ratioLayout,ratioSlot] | _=>cases o <;> simp [ratioLayout,ratioSlot])
      | ratio j=>
        have hh:=congrFun hv (RatioPreserve.Bank.ratio j)
        simpa [project,ratioLayout,ratioSlot,RatioPreserve.owners,postRatio] using hh
      | saved=>
        have hh:=congrFun hv RatioPreserve.Bank.saved
        simpa [project,ratioLayout,ratioSlot,RatioPreserve.owners,postRatio,clean] using hh
      | scratch=>
        have hh:=congrFun hv RatioPreserve.Bank.scratch
        simpa [project,ratioLayout,ratioSlot,RatioPreserve.owners,postRatio,clean] using hh
    | _=>exact hf _ (by intro j;cases j with | arg o=>cases o <;> simp [ratioLayout,ratioSlot] | _=>simp [ratioLayout,ratioSlot])
  rw [he] at ht
  exact ⟨n,hn,ht⟩

private theorem decisionStep (w:ℕ) (a b:Record) (tail:List Bool) :
    TM2.step machine (state (some .decideKeep) none (postRatio w a b tail))=
      some (state (some (.clearFactor false (decide (a.num*b.den≤b.num*a.den))))
        (some (decide (a.num*b.den≤b.num*a.den))) (postDecision w a b tail)) := by
  rfl

set_option linter.unusedSimpArgs false in
private theorem clearFactorStep (side keep x:Bool) (xs:List Bool) (s:∀k:Bank,List (Alphabet k)) (r:Register)
    (hs:s (factorBank side)=x::xs) :
    TM2.step machine (state (some (.clearFactor side keep)) r s)=
      some (state (some (.clearFactor side keep)) (some x) (Function.update s (factorBank side) xs)) := by
  simp [TM2.step,TM2.stepAux,machine,state,go,hs]

set_option linter.unusedSimpArgs false in
private theorem clearFactorEnd (side keep:Bool) (s:∀k:Bank,List (Alphabet k)) (r:Register)
    (hs:s (factorBank side)=[]) :
    TM2.step machine (state (some (.clearFactor side keep)) r s)=
      some (state (some (if side then .flag .num keep else .clearFactor true keep)) none s) := by
  simp [TM2.step,TM2.stepAux,machine,state,go,hs,Function.update_eq_self]

theorem clearFactorRun (side keep:Bool) (xs:List Bool) (s:∀k:Bank,List (Alphabet k)) (r:Register)
    (hxs:s (factorBank side)=xs) :
    ∃ z,Ticks (TM2.step machine) xs.length
      (state (some (.clearFactor side keep)) r s)
      (state (some (.clearFactor side keep)) z (Function.update s (factorBank side) [])) := by
  induction xs generalizing s r with
  | nil=>
    have he : Function.update s (factorBank side) []=s := by rw [←hxs,Function.update_eq_self]
    exact ⟨r,by rw [he];exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (Function.update s (factorBank side) xs) (some x) (by simp)
    have hh:=Ticks.cons (clearFactorStep side keep x xs s r hxs) hz
    exact ⟨z,by simpa [Function.update_idem] using hh⟩

theorem cleanup (w:ℕ) (a b:Record) (tail:List Bool) :
    Ticks (TM2.step machine) (2*w+3)
      (state (some .decideKeep) none (postRatio w a b tail))
      (state (some (.flag .num (decide (a.num*b.den≤b.num*a.den)))) none
        (clean tail (BestLoad.word w a) (BestLoad.word w b))) := by
  let keep:=decide (a.num*b.den≤b.num*a.den)
  let s:=postDecision w a b tail
  let s1:=Function.update s (factorBank false) []
  let s2:=Function.update s1 (factorBank true) []
  have h1:=ticks_one (decisionStep w a b tail)
  have hleft:s (factorBank false)=bits w b.den := rfl
  obtain ⟨r2,h2⟩:=clearFactorRun false keep (bits w b.den) s (some keep) hleft
  have h3:=ticks_one (clearFactorEnd false keep s1 r2 (by simp [s1]))
  have hright:s1 (factorBank true)=bits w a.den:=rfl
  obtain ⟨r4,h4⟩:=clearFactorRun true keep (bits w a.den) s1 none hright
  have h5:=ticks_one (clearFactorEnd true keep s2 r4 (by simp [s2]))
  have he:s2=clean tail (BestLoad.word w a) (BestLoad.word w b) := by
    funext k
    cases k with
    | ratioScratch j=>
      cases j with
      | ratio j=>
        cases j with
        | mul side j=>cases side <;> cases j with
          | inner j=>cases j <;> rfl
          | _=>rfl
        | _=>rfl
      | _=>rfl
    | _=>rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5
  rw [he] at ht
  rw [show 2*w+3=1+w+1+w+1 by omega]
  simpa [bits_length,keep] using ht

set_option linter.unusedSimpArgs false in
private theorem flagStep (f:Field) (keep:Bool) (tail:List Bool) (old fresh:Field→List Bool) :
    TM2.step machine (state (some (.flag f keep)) none (clean tail old fresh))=
      some (state (some (.choose f keep (.choose .choose))) none
        (Function.update (clean tail old fresh) .flag [keep])) := by
  simp [TM2.step,TM2.stepAux,machine,state,clean,go,Function.update]

theorem choose_field (f:Field) (keep:Bool) (tail:List Bool) (old fresh:Field→List Bool) :
    ∃ n≤6*((old f).length+(fresh f).length)+12,Ticks (TM2.step machine) n
      (state (some (.flag f keep)) none (clean tail old fresh))
      (state (some (chooseNext f keep none)) none (clean tail
        (Function.update old f (if keep then old f else fresh f)) (Function.update fresh f []))) := by
  have h1:=ticks_one (flagStep f keep tail old fresh)
  obtain ⟨m,hm,hchoose⟩:=ChooseField.encoded_choose_field keep (old f) (fresh f) none
  let s:=Function.update (clean tail old fresh) .flag [keep]
  have rel:Related (chooseLayout f) (Phase.choose f keep) (chooseNext f keep)
    (ChooseField.cfg (some (.choose .choose)) none (old f) (fresh f) [keep] [] [] [] [])
    (state (some (.choose f keep (.choose .choose))) none s) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,chooseLayout,chooseSlot,ChooseField.cfg,ChooseField.owners,state,s,clean,Function.update]
  obtain ⟨t,ht,hv,hf⟩:=halt_to_next (chooseLayout f) (Phase.choose f keep) (chooseNext f keep)
    ChooseField.machine machine (fun _=>rfl) hchoose rel
  have he:t=clean tail (Function.update old f (if keep then old f else fresh f)) (Function.update fresh f []) := by
    funext k
    cases k with
    | record side j=>
      by_cases hj:j=f
      · subst j;cases side
        · have hh:=congrFun hv ChooseField.Bank.old
          simpa [project,chooseLayout,chooseSlot,ChooseField.owners,clean] using hh
        · have hh:=congrFun hv ChooseField.Bank.fresh
          simpa [project,chooseLayout,chooseSlot,ChooseField.owners,clean] using hh
      · have hh:=hf (.record side j) (by intro k;cases k <;> simp [chooseLayout,chooseSlot,hj])
        cases side
        · change t (.record false j)=(Function.update old f (if keep then old f else fresh f)) j
          rw [Function.update_of_ne hj]
          simpa [state,s,clean,Function.update] using hh
        · change t (.record true j)=(Function.update fresh f []) j
          rw [Function.update_of_ne hj]
          simpa [state,s,clean,Function.update] using hh
    | flag=>have hh:=congrFun hv ChooseField.Bank.flag;simpa [project,chooseLayout,chooseSlot,ChooseField.owners,clean] using hh
    | rev=>have hh:=congrFun hv ChooseField.Bank.rev;simpa [project,chooseLayout,chooseSlot,ChooseField.owners,clean] using hh
    | buffer=>have hh:=congrFun hv ChooseField.Bank.buffer;simpa [project,chooseLayout,chooseSlot,ChooseField.owners,clean] using hh
    | saved=>have hh:=congrFun hv ChooseField.Bank.saved;simpa [project,chooseLayout,chooseSlot,ChooseField.owners,clean] using hh
    | chooseScratch=>have hh:=congrFun hv ChooseField.Bank.scratch;simpa [project,chooseLayout,chooseSlot,ChooseField.owners,clean] using hh
    | _=>exact hf _ (by intro k;cases k <;> simp [chooseLayout,chooseSlot])
  rw [he] at ht
  exact ⟨1+m,by omega,ticks_join h1 ht⟩

end SharpSparseBases.Algorithm.Binary.BestScan
