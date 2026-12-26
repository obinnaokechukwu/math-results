module
public import SharpSparseBases.AlgorithmMachinePacket
public import SharpSparseBases.AlgorithmMachineFieldParse
public import SharpSparseBases.AlgorithmMachineStackLinker
import Mathlib.Tactic
/-! Actual mask-weight dot product over a literal raw list of
fixed-width integer cleared weights. Every mask bit is consumed and
saved; selected weights are physically added to the accumulator, and
unselected weights are paid-pop discarded. The original mask is restored
and the exact running numerator remains on a dedicated bank. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightScan
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | mask | saved | stream | count | parseRev | weight
  | running | packRev | packet | addScratch
deriving DecidableEq, Repr, Fintype
inductive Phase | next | parse (selected:Bool) (p:FieldParse.Phase) | discard
  | pack (p:Packet.Phase) | add (p:AdditionTM2.Phase) | restore | done
deriving DecidableEq, Repr
instance : Inhabited Phase:=⟨.next⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register

def parseSlot:FieldParse.Bank→Bank
  | .stream=>.stream | .count=>.count | .rev=>.parseRev | .out=>.weight
def parseLayout:Layout FieldParse.Alphabet Alphabet:=
  ⟨⟨parseSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def packSlot:Packet.Bank→Bank
  | .x=>.running | .y=>.weight | .work=>.packRev | .out=>.packet
def packLayout:Layout Packet.Alphabet Alphabet:=
  ⟨⟨packSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def addSlot:AdditionTM2.Bank→Bank
  | .input=>.packet | .acc=>.addScratch | .output=>.running
def addLayout:Layout AdditionTM2.Alphabet Alphabet:=
  ⟨⟨addSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def parseNext (b:Bool) (_:Register):Phase:=if b then .pack .first else .discard

def machine:Phase→Stmt
  | .next=>.pop .mask (fun _ b=>b) (.branch Option.isSome
      (.push .saved (fun b=>b.getD false) (.goto fun b=>.parse (b.getD false) (.length false))) (go .restore))
  | .parse b p=>relocate parseLayout (Phase.parse b) (parseNext b) (FieldParse.machine p)
  | .discard=>.pop .weight (fun _ b=>b) (.branch Option.isSome (go .discard) (go .next))
  | .pack p=>relocate packLayout Phase.pack (fun _=>.add (.read true)) (Packet.machine p)
  | .add p=>relocate addLayout Phase.add (fun _=>.next) (AdditionTM2.machine p)
  | .restore=>.pop .saved (fun _ b=>b) (.branch Option.isSome
      (.push .mask (fun b=>b.getD false) (go .restore)) (go .done))
  | .done=>.halt

def owners (mask saved stream weight running packet:List Bool):Bank→List Bool
  | .mask=>mask | .saved=>saved | .stream=>stream | .weight=>weight | .running=>running | .packet=>packet | _=>[]
def cfg (p:Option Phase) (r:Register) (mask saved stream weight running packet:List Bool):Cfg:=
  ⟨p,r,owners mask saved stream weight running packet⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | next=>decide
  | parse b p=>rw [machine,relocate_calls];exact (FieldParse.stack_calls p).trans (by decide)
  | discard=>decide
  | pack p=>rw [machine,relocate_calls];exact Packet.stack_calls p
  | add p=>rw [machine,relocate_calls];exact (AdditionTM2.stack_calls p).trans (by decide)
  | restore=>decide
  | done=>decide

set_option linter.unusedSimpArgs false in
theorem nextStep (b:Bool) (mask saved stream running:List Bool) (r:Register):
    TM2.step machine (cfg (some .next) r (b::mask) saved stream [] running [])=
      some (cfg (some (.parse b (.length false))) (some b) mask (b::saved) stream [] running []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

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

theorem parseRun (b:Bool) (mask saved word stream running:List Bool) :
    Ticks (TM2.step machine) (4*word.length+4)
      (cfg (some (.parse b (.length false))) (some b) mask saved (FieldParse.wire word++stream) [] running [])
      (cfg (some (parseNext b none)) none mask saved stream word running []) := by
  have h:=FieldParse.encoded_forward_field word stream (some b)
  apply liftExact parseLayout (Phase.parse b) (parseNext b) FieldParse.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | stream=>exact (hj .stream rfl).elim
    | weight=>exact (hj .out rfl).elim
    | _=>rfl

theorem packRun (mask saved stream:List Bool) (w a x:ℕ) :
    Ticks (TM2.step machine) (4*w+3) (cfg (some (.pack .first)) none mask saved stream (bits w x) (bits w a) [])
      (cfg (some (.add (.read true))) none mask saved stream [] [] (ConditionalMachine.interleave (bits w a) (bits w x))) := by
  have h:=Packet.packet_run (bits w a) (bits w x) (by simp [bits_length]) none
  rw [bits_length] at h
  apply liftExact packLayout Phase.pack (fun _=>.add (.read true)) Packet.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | weight=>exact (hj .y rfl).elim
    | running=>exact (hj .x rfl).elim
    | packet=>exact (hj .out rfl).elim
    | _=>rfl

theorem addRun (mask saved stream:List Bool) (w a x:ℕ) (h:a+x<2^w) :
    ∃n≤5*w+3,∃z,Ticks (TM2.step machine) n
      (cfg (some (.add (.read true))) none mask saved stream [] [] (ConditionalMachine.interleave (bits w a) (bits w x)))
      (cfg (some .next) z mask saved stream [] (bits w (a+x)) []) := by
  obtain ⟨n,hn,z,h⟩:=AdditionTM2.encoded_addition w a x h
  refine ⟨n,hn,z,?_⟩
  apply liftExact addLayout Phase.add (fun _=>.next) AdditionTM2.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | running=>exact (hj .output rfl).elim
    | packet=>exact (hj .input rfl).elim
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem discardStep (x:Bool) (mask saved stream word running:List Bool) (r:Register):
    TM2.step machine (cfg (some .discard) r mask saved stream (x::word) running [])=
      some (cfg (some .discard) (some x) mask saved stream word running []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem discardEnd (mask saved stream running:List Bool) (r:Register):
    TM2.step machine (cfg (some .discard) r mask saved stream [] running [])=
      some (cfg (some .next) none mask saved stream [] running []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem discardRun (mask saved stream word running:List Bool) (r:Register):
    Ticks (TM2.step machine) (word.length+1) (cfg (some .discard) r mask saved stream word running [])
      (cfg (some .next) none mask saved stream [] running []):=by
  induction word generalizing r with
  | nil=>simpa using ticks_one (discardEnd mask saved stream running r)
  | cons x xs ih=>simpa [Nat.add_comm,Nat.add_assoc] using
      (ticks_join (ticks_one (discardStep x mask saved stream xs running r)) (ih (some x)))

def term (b:Bool) (x:ℕ):ℕ:=if b then x else 0
def dot (mask:List Bool) (weights:List ℕ):ℕ:=(List.zipWith term mask weights).sum
def rawWeights (w:ℕ) (weights:List ℕ):List Bool:=weights.flatMap fun x=>FieldParse.wire (bits w x)

theorem oneStep (w a x:ℕ) (b:Bool) (mask saved stream:List Bool) (r:Register)
    (h:a+term b x<2^w) :
    ∃n≤13*w+12,∃z,Ticks (TM2.step machine) n
      (cfg (some .next) r (b::mask) saved (FieldParse.wire (bits w x)++stream) [] (bits w a) [])
      (cfg (some .next) z mask (b::saved) stream [] (bits w (a+term b x)) []) := by
  have h1:=ticks_one (nextStep b mask saved (FieldParse.wire (bits w x)++stream) (bits w a) r)
  have h2:=parseRun b mask (b::saved) (bits w x) stream (bits w a)
  rw [bits_length] at h2
  cases b with
  | false=>
    have h3:=discardRun mask (false::saved) stream (bits w x) (bits w a) none
    rw [bits_length] at h3
    refine ⟨1+(4*w+4)+(w+1),?_,none,?_⟩
    · omega
    · simpa [term] using ticks_join (ticks_join h1 h2) h3
  | true=>
    have h3:=packRun mask (true::saved) stream w a x
    obtain ⟨n,hn,z,h4⟩:=addRun mask (true::saved) stream w a x (by simpa [term] using h)
    refine ⟨1+(4*w+4)+(4*w+3)+n,?_,z,?_⟩
    · omega
    · simpa [term] using ticks_join (ticks_join (ticks_join h1 h2) h3) h4


theorem scanRun (w a:ℕ) (mask saved:List Bool) (weights:List ℕ) (stream:List Bool)
    (r:Register) (he:mask.length=weights.length) (h:a+dot mask weights<2^w) :
    ∃n≤mask.length*(13*w+12),∃z,Ticks (TM2.step machine) n
      (cfg (some .next) r mask saved (rawWeights w weights++stream) [] (bits w a) [])
      (cfg (some .next) z [] (mask.reverse++saved) stream [] (bits w (a+dot mask weights)) []) := by
  induction mask generalizing a saved weights r with
  | nil=>
    cases weights with
    | nil=>exact ⟨0,by simp,r,.nil _⟩
    | cons y ys=>simp at he
  | cons b mask ih=>
    cases weights with
    | nil=>simp at he
    | cons x weights=>
      have he':mask.length=weights.length:=by simpa using he
      have hs:a+term b x<2^w:=by
        simp [dot] at h
        omega
      obtain ⟨n,hn,z,h1⟩:=oneStep w a x b mask saved (rawWeights w weights++stream) r hs
      have ht:a+term b x+dot mask weights<2^w:=by
        simpa [dot,Nat.add_assoc] using h
      obtain ⟨m,hm,z2,h2⟩:=ih (a+term b x) (b::saved) weights z he' ht
      refine ⟨n+m,?_,z2,?_⟩
      · simp only [List.length_cons,Nat.add_mul,one_mul];omega
      · simpa [rawWeights,dot,List.append_assoc,Nat.add_assoc] using ticks_join h1 h2

set_option linter.unusedSimpArgs false in
theorem nextEnd (saved running:List Bool) (r:Register):
    TM2.step machine (cfg (some .next) r [] saved [] [] running [])=
      some (cfg (some .restore) none [] saved [] [] running []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
theorem restoreStep (b:Bool) (mask saved running:List Bool) (r:Register):
    TM2.step machine (cfg (some .restore) r mask (b::saved) [] [] running [])=
      some (cfg (some .restore) (some b) (b::mask) saved [] [] running []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem restoreEnd (mask running:List Bool) (r:Register):
    TM2.step machine (cfg (some .restore) r mask [] [] [] running [])=
      some (cfg (some .done) none mask [] [] [] running []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem restoreRun (mask saved running:List Bool) (r:Register):
    Ticks (TM2.step machine) (saved.length+1) (cfg (some .restore) r mask saved [] [] running [])
      (cfg (some .done) none (saved.reverse++mask) [] [] [] running []) := by
  induction saved generalizing mask r with
  | nil=>simpa using ticks_one (restoreEnd mask running r)
  | cons x xs ih=>simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (restoreStep x mask xs running r)) (ih (x::mask) (some x)))

def clock (w L:ℕ):ℕ:=L*(13*w+13)+3

theorem encoded_dot (w:ℕ) (mask:List Bool) (weights:List ℕ)
    (he:mask.length=weights.length) (h:dot mask weights<2^w) :
    ∃n≤clock w mask.length,
      Ticks (TM2.step machine) n
        (cfg (some .next) none mask [] (rawWeights w weights) [] (bits w 0) [])
        (cfg none none mask [] [] [] (bits w (dot mask weights)) []) := by
  obtain ⟨n,hn,z,h1⟩:=scanRun w 0 mask [] weights [] none he (by simpa using h)
  simp only [List.append_nil,Nat.zero_add] at h1
  have h2:=ticks_one (nextEnd mask.reverse (bits w (dot mask weights)) z)
  have h3:=restoreRun [] mask.reverse (bits w (dot mask weights)) none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h3
  have h4:TM2.step machine (cfg (some .done) none mask [] [] [] (bits w (dot mask weights)) [])=
      some (cfg none none mask [] [] [] (bits w (dot mask weights)) []):=rfl
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one h4)⟩
  unfold clock
  rw [show 13*w+13=13*w+12+1 by omega,Nat.mul_add,Nat.mul_one]
  omega

theorem rawWeights_length (w:ℕ) (weights:List ℕ):(rawWeights w weights).length=weights.length*(2*w+1) := by
  induction weights with
  | nil=>simp [rawWeights]
  | cons x xs ih=>
    simp [rawWeights,FieldParse.wire,bits_length,Nat.add_mul] at *
    rw [show w+(w+1)=2*w+1 by omega]
    omega

def inputSize (w L:ℕ):ℕ:=L*(2*w+1)+L+w

set_option linter.unusedTactic false in
theorem input_bound (w:ℕ) (mask:List Bool) (weights:List ℕ) (he:mask.length=weights.length) :
    Bounded (cfg (some .next) none mask [] (rawWeights w weights) [] (bits w 0) []).stk (inputSize w mask.length) := by
  intro k
  cases k <;> simp [cfg,owners,inputSize,bits_length,rawWeights_length,←he] <;> omega

def ordinaryClock (w L:ℕ):ℕ:=
  let n:=clock w L
  n*(1+3*(2*(inputSize w L+3*n)+3))

theorem encoded_dot_one_tape (w:ℕ) (mask:List Bool) (weights:List ℕ)
    (he:mask.length=weights.length) (h:dot mask weights<2^w) :
    ∃ z:TapeCfg Alphabet Phase Register,∃t≤ordinaryClock w mask.length,
      TrCfg (cfg none none mask [] [] [] (bits w (dot mask weights)) []) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputSize w mask.length)
        (cfg (some .next) none mask [] (rawWeights w weights) [] (bits w 0) [])) z := by
  obtain ⟨n,hn,ht⟩:=encoded_dot w mask weights he h
  have hb:=input_bound w mask weights he
  obtain ⟨z,t,hclock,hrel,hrun⟩:=translate_run machine ht (packedTape_related _ _ hb) _ 3 hb stack_calls
  refine ⟨z,t,hclock.trans ?_,hrel,hrun⟩
  unfold ordinaryClock
  exact Nat.mul_le_mul hn (by omega)

end SharpSparseBases.Algorithm.Binary.WeightScan
