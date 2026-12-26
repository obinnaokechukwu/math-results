module
public import SharpSparseBases.AlgorithmMachineBestStep
public import SharpSparseBases.AlgorithmMachineFieldParse

/-! Serial raw best-trial record update. All six fields are loaded from
one actual unary-length-delimited raw bit stream into the physical
arithmetic/payload owners, with paid reverse orientation for multipliers.
Then the ordinary best-step controller returns the selected physical
payload. No preloaded multi-bank computation is postulated. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.BestRaw
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Field | a | d | c | b | old | fresh
deriving DecidableEq, Repr, Fintype

def reversed : Field→Bool
  | .a|.c=>true | _=>false

def target : Field→BestStep.Bank
  | .a=>.ratio (.mul false .multiplier)
  | .d=>.ratio (.mul false .factor)
  | .c=>.ratio (.mul true .multiplier)
  | .b=>.ratio (.mul true .factor)
  | .old=>.old | .fresh=>.fresh

inductive Bank | stream | count | scratch | core (b:BestStep.Bank)
deriving DecidableEq, Repr, Fintype
inductive Phase | parse (f:Field) (p:FieldParse.Phase) | core (p:BestStep.Phase) | done
deriving DecidableEq, Repr
instance : Inhabited Phase:=⟨.parse .a (.length true)⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register

def next (f:Field) (_:Register):Phase :=
  match f with
  | .a=>.parse .d (.length false)
  | .d=>.parse .c (.length true)
  | .c=>.parse .b (.length false)
  | .b=>.parse .old (.length false)
  | .old=>.parse .fresh (.length false)
  | .fresh=>.core (.ratio (.mul false RatioCompare.mulInit))

def parseSlot (f:Field):FieldParse.Bank→Bank
  | .stream=>.stream | .count=>.count
  | .rev=>if reversed f then .core (target f) else .scratch
  | .out=>if reversed f then .scratch else .core (target f)

def parseLayout (f:Field):Layout FieldParse.Alphabet Alphabet :=
  ⟨⟨parseSlot f,by intro i j h;cases f <;> cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def coreLayout : Layout BestStep.Alphabet Alphabet :=
  ⟨⟨Bank.core,fun _ _ h=>Bank.core.inj h⟩,fun _=>Equiv.refl Bool⟩

def machine : Phase→Stmt
  | .parse f p=>relocate (parseLayout f) (Phase.parse f) (next f) (FieldParse.machine p)
  | .core p=>relocate coreLayout Phase.core (fun _=>.done) (BestStep.machine p)
  | .done=>.halt

def rawInput (w a b c d:ℕ) (old fresh:List Bool):List Bool :=
  FieldParse.wire (bits w a)++FieldParse.wire (bits w d)++FieldParse.wire (bits w c)++
    FieldParse.wire (bits w b)++FieldParse.wire old++FieldParse.wire fresh

def state (p:Option Phase) (r:Register) (s:∀k:Bank,List (Alphabet k)):Cfg:=⟨p,r,s⟩

def input (raw:List Bool):Cfg :=
  state (some (.parse .a (.length true))) none (fun k=>if k=.stream then raw else [])

def terminalOwners (w a b c d:ℕ) (old fresh:List Bool):∀k:Bank,List (Alphabet k)
  | .core k=>BestStep.terminalOwners w a b c d old fresh k
  | _=>[]

theorem stack_calls (p:Phase):stackCalls (machine p)≤3 := by
  cases p with
  | parse f p=>rw [machine,relocate_calls];exact (FieldParse.stack_calls p).trans (by decide)
  | core p=>rw [machine,relocate_calls];exact BestStep.stack_calls p
  | done=>decide

theorem parse_stage (f:Field) (xs tail:List Bool) (s:∀ k:Bank,List (Alphabet k)) (r:Register)
    (hs:s .stream=FieldParse.wire xs++tail) (hcount:s .count=[]) (hscratch:s .scratch=[]) (hblank:s (.core (target f))=[]) :
    ∃ n≤4*xs.length+4,
      Ticks (TM2.step machine) n (state (some (.parse f (.length (reversed f)))) r s)
        (state (some (next f none)) none
          (Function.update (Function.update s .stream tail) (.core (target f))
            (if reversed f then xs.reverse else xs))) := by
  by_cases ho:reversed f=true
  · have hrslot:parseSlot f .rev=.core (target f):=by rw [parseSlot,ite_eq_left ho]
    have hfslot:parseSlot f .out=.scratch:=by rw [parseSlot,ite_eq_left ho]
    have h:=FieldParse.encoded_reverse_field xs tail r
    have rel:Related (parseLayout f) (Phase.parse f) (next f)
        (FieldParse.cfg (some (.length true)) r (FieldParse.wire xs++tail) [] [] [])
        (state (some (.parse f (.length (reversed f)))) r s) := by
      refine ⟨by simp [state,ho,Label,FieldParse.cfg],rfl,?_⟩
      funext j
      change (s (parseSlot f j)).map id=FieldParse.owners (FieldParse.wire xs++tail) [] [] [] j
      cases j
      · simp [parseSlot,hs,FieldParse.owners]
      · simp [parseSlot,hcount,FieldParse.owners]
      · rw [List.map_id_fun]
        exact (@congrArg Bank (List Bool) _ _ (fun k=>s k) hrslot).trans hblank
      · rw [List.map_id_fun]
        exact (@congrArg Bank (List Bool) _ _ (fun k=>s k) hfslot).trans hscratch
    obtain ⟨t,ht,hv,hframe⟩:=halt_to_next (parseLayout f) (Phase.parse f) (next f)
      FieldParse.machine machine (fun _=>rfl) h rel
    have he:t=Function.update (Function.update s .stream tail) (.core (target f)) xs.reverse := by
      funext k
      by_cases hk:k=.core (target f)
      · subst k
        have hh:=congrFun hv FieldParse.Bank.rev
        change (t (parseSlot f .rev)).map id=xs.reverse at hh
        rw [List.map_id_fun] at hh
        rw [Function.update_self]
        exact (@congrArg Bank (List Bool) _ _ (fun k=>t k) hrslot).symm.trans hh
      · rw [Function.update_of_ne hk]
        by_cases hstream:k=.stream
        · subst k
          have hh:=congrFun hv FieldParse.Bank.stream
          simpa [project,parseLayout,parseSlot,FieldParse.owners] using hh
        · rw [Function.update_of_ne hstream]
          by_cases hct:k=.count
          · subst k
            have hh:=congrFun hv FieldParse.Bank.count
            simpa [project,parseLayout,parseSlot,FieldParse.owners,hcount] using hh
          · by_cases hsc:k=.scratch
            · subst k
              have hh:=congrFun hv FieldParse.Bank.out
              change (t (parseSlot f .out)).map id=[] at hh
              rw [List.map_id_fun] at hh
              exact (@congrArg Bank (List Bool) _ _ (fun k=>t k) hfslot).symm.trans (hh.trans hscratch.symm)
            · exact hframe k (by intro j;cases j <;> simp [parseLayout,parseSlot,ho,hstream,hct,hsc,hk])
    rw [he] at ht
    exact ⟨3*xs.length+3,by omega,by simpa [state,ho] using ht⟩
  · have hrslot:parseSlot f .rev=.scratch:=by rw [parseSlot,ite_eq_right ho]
    have hfslot:parseSlot f .out=.core (target f):=by rw [parseSlot,ite_eq_right ho]
    have h:=FieldParse.encoded_forward_field xs tail r
    have rel:Related (parseLayout f) (Phase.parse f) (next f)
        (FieldParse.cfg (some (.length false)) r (FieldParse.wire xs++tail) [] [] [])
        (state (some (.parse f (.length (reversed f)))) r s) := by
      refine ⟨by simp [state,ho,Label,FieldParse.cfg],rfl,?_⟩
      funext j
      change (s (parseSlot f j)).map id=FieldParse.owners (FieldParse.wire xs++tail) [] [] [] j
      cases j
      · simp [parseSlot,hs,FieldParse.owners]
      · simp [parseSlot,hcount,FieldParse.owners]
      · rw [List.map_id_fun]
        exact (@congrArg Bank (List Bool) _ _ (fun k=>s k) hrslot).trans hscratch
      · rw [List.map_id_fun]
        exact (@congrArg Bank (List Bool) _ _ (fun k=>s k) hfslot).trans hblank
    obtain ⟨t,ht,hv,hframe⟩:=halt_to_next (parseLayout f) (Phase.parse f) (next f)
      FieldParse.machine machine (fun _=>rfl) h rel
    have he:t=Function.update (Function.update s .stream tail) (.core (target f)) xs := by
      funext k
      by_cases hk:k=.core (target f)
      · subst k
        have hh:=congrFun hv FieldParse.Bank.out
        change (t (parseSlot f .out)).map id=xs at hh
        rw [List.map_id_fun] at hh
        rw [Function.update_self]
        exact (@congrArg Bank (List Bool) _ _ (fun k=>t k) hfslot).symm.trans hh
      · rw [Function.update_of_ne hk]
        by_cases hstream:k=.stream
        · subst k
          have hh:=congrFun hv FieldParse.Bank.stream
          simpa [project,parseLayout,parseSlot,FieldParse.owners] using hh
        · rw [Function.update_of_ne hstream]
          by_cases hct:k=.count
          · subst k
            have hh:=congrFun hv FieldParse.Bank.count
            simpa [project,parseLayout,parseSlot,FieldParse.owners,hcount] using hh
          · by_cases hsc:k=.scratch
            · subst k
              have hh:=congrFun hv FieldParse.Bank.rev
              change (t (parseSlot f .rev)).map id=[] at hh
              rw [List.map_id_fun] at hh
              exact (@congrArg Bank (List Bool) _ _ (fun k=>t k) hrslot).symm.trans (hh.trans hscratch.symm)
            · exact hframe k (by intro j;cases j <;> simp [parseLayout,parseSlot,ho,hstream,hct,hsc,hk])
    rw [he] at ht
    exact ⟨_,le_rfl,by simpa [state,ho] using ht⟩

def rawClock (w:ℕ) (old fresh:List Bool):ℕ:=
  56*w^2+56*w+46+6*(old.length+fresh.length)

theorem encoded_raw_best (w a b c d:ℕ) (old fresh:List Bool)
    (ha:a<2^w) (hb:b<2^w) (hc:c<2^w) (hd:d<2^w)
    (had:a*d<2^w) (hcb:c*b<2^w) :
    ∃ n≤rawClock w old fresh,Ticks (TM2.step machine) n (input (rawInput w a b c d old fresh))
      (state none none (terminalOwners w a b c d old fresh)) := by
  let t6:List Bool:=[]
  let t5:=FieldParse.wire fresh
  let t4:=FieldParse.wire old++t5
  let t3:=FieldParse.wire (bits w b)++t4
  let t2:=FieldParse.wire (bits w c)++t3
  let t1:=FieldParse.wire (bits w d)++t2
  let s0:=(input (rawInput w a b c d old fresh)).stk
  let s1:=Function.update (Function.update s0 .stream t1) (.core (target .a)) (bits w a).reverse
  let s2:=Function.update (Function.update s1 .stream t2) (.core (target .d)) (bits w d)
  let s3:=Function.update (Function.update s2 .stream t3) (.core (target .c)) (bits w c).reverse
  let s4:=Function.update (Function.update s3 .stream t4) (.core (target .b)) (bits w b)
  let s5:=Function.update (Function.update s4 .stream t5) (.core (target .old)) old
  let s6:=Function.update (Function.update s5 .stream t6) (.core (target .fresh)) fresh
  have hzero:s0 .stream=FieldParse.wire (bits w a)++t1:=by simp [s0,input,state,rawInput,t1,t2,t3,t4,t5,List.append_assoc]
  obtain ⟨n1,hn1,h1⟩:=parse_stage .a (bits w a) t1 s0 none hzero rfl rfl rfl
  obtain ⟨n2,hn2,h2⟩:=parse_stage .d (bits w d) t2 s1 none rfl rfl rfl rfl
  obtain ⟨n3,hn3,h3⟩:=parse_stage .c (bits w c) t3 s2 none rfl rfl rfl rfl
  obtain ⟨n4,hn4,h4⟩:=parse_stage .b (bits w b) t4 s3 none rfl rfl rfl rfl
  obtain ⟨n5,hn5,h5⟩:=parse_stage .old old t5 s4 none rfl rfl rfl rfl
  obtain ⟨n6,hn6,h6⟩:=parse_stage .fresh fresh t6 s5 none (by simp [t5,t6,s5]) rfl rfl rfl
  have hp:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6
  change Ticks (TM2.step machine) (n1+n2+n3+n4+n5+n6) (input (rawInput w a b c d old fresh))
    (state (some (.core (.ratio (.mul false RatioCompare.mulInit)))) none s6) at hp
  obtain ⟨n,hn,hbest⟩:=BestStep.encoded_best_step w a b c d old fresh ha hb hc hd had hcb
  have rel:Related coreLayout Phase.core (fun _=>.done) (BestStep.input w a b c d old fresh)
      (state (some (.core (.ratio (.mul false RatioCompare.mulInit)))) none s6) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (s6 (.core k)).map id=(BestStep.input w a b c d old fresh).stk k
    rw [List.map_id_fun]
    cases k with
    | ratio j=>
      cases j with
      | mul side k=>
        cases side <;> cases k with
        | inner k=>cases k <;> rfl
        | _=>rfl
      | _=>rfl
    | _=>rfl
  obtain ⟨t,ht,hv,hf⟩:=halt_to_next coreLayout Phase.core (fun _=>.done) BestStep.machine machine (fun _=>rfl) hbest rel
  have he:t=terminalOwners w a b c d old fresh := by
    funext k
    cases k with
    | core k=>
      have hh:=congrFun hv k
      change (t (.core k)).map id=BestStep.terminalOwners w a b c d old fresh k at hh
      simpa [terminalOwners] using hh
    | stream=>exact hf _ (by intro j h;cases h)
    | count=>exact hf _ (by intro j h;cases h)
    | scratch=>exact hf _ (by intro j h;cases h)
  rw [he] at ht
  have hf' : TM2.step machine (state (some .done) none (terminalOwners w a b c d old fresh))=
      some (state none none (terminalOwners w a b c d old fresh)) := rfl
  refine ⟨_,?_,ticks_join (ticks_join hp ht) (ticks_one hf')⟩
  simp only [bits_length] at *
  unfold rawClock BestStep.stepClock at *
  omega

def ordinaryClock (w:ℕ) (old fresh:List Bool):ℕ:=
  let t:=rawClock w old fresh
  let size:=8*w+2*old.length+2*fresh.length+6
  t*(1+3*(2*(size+t*3)+3))

def tapeInput (raw:List Bool):TapeCfg Alphabet Phase Register := TM1.init (trInit Bank.stream raw)
theorem input_related (raw:List Bool):TrCfg (input raw) (tapeInput raw) := by
  have he:TM2.init Bank.stream raw=input raw:=by
    change (⟨_,none,Function.update default Bank.stream raw⟩ : Cfg)=_
    unfold input state
    congr 1
    funext k;cases k <;> rfl
  rw [←he]
  exact trCfg_init (Γ:=Alphabet) (Λ:=Phase) (σ:=Register) Bank.stream raw

theorem rawInput_length (w a b c d:ℕ) (old fresh:List Bool):
    (rawInput w a b c d old fresh).length=8*w+2*old.length+2*fresh.length+6 := by
  simp [rawInput,FieldParse.wire,bits_length]
  omega

theorem encoded_one_tape (w a b c d:ℕ) (old fresh:List Bool)
    (ha:a<2^w) (hb:b<2^w) (hc:c<2^w) (hd:d<2^w)
    (had:a*d<2^w) (hcb:c*b<2^w) :
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock w old fresh,
      TrCfg (state none none (terminalOwners w a b c d old fresh)) z ∧
      Ticks (TM1.step (tr machine)) t (tapeInput (rawInput w a b c d old fresh)) z := by
  obtain ⟨n,hn,ht⟩:=encoded_raw_best w a b c d old fresh ha hb hc hd had hcb
  have hB:Bounded (input (rawInput w a b c d old fresh)).stk (8*w+2*old.length+2*fresh.length+6) := by
    intro k;cases k <;> simp [input,state,rawInput_length]
  obtain ⟨z,t,hclock,hrel,htr⟩:=translate_run machine ht (input_related _) _ 3 hB stack_calls
  refine ⟨z,t,hclock.trans ?_,hrel,htr⟩
  unfold ordinaryClock
  exact Nat.mul_le_mul hn (by omega)

end SharpSparseBases.Algorithm.Binary.BestRaw
