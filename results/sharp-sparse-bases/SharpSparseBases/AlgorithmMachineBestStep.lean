module
public import SharpSparseBases.AlgorithmMachineRatioCompare
public import SharpSparseBases.AlgorithmMachineChooseWord

/-! Actual best-trial update from two prepared ratio records, retaining the
first on ties. The cross product comparison is a true arithmetic machine,
and its physical decision bit selects a literal payload by destructive
transfer. The prepared input packs four binary fields and the two actual
payload lists; the tape representation is explicitly defined. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.BestStep
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | ratio (b:RatioCompare.Bank) | old | fresh | reverse | out
deriving DecidableEq, Repr, Fintype
inductive Phase | ratio (p:RatioCompare.Phase) | choose (p:ChooseWord.Phase) | done
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register

def ratioLayout : Layout RatioCompare.Alphabet Alphabet :=
  ⟨⟨Bank.ratio,fun _ _ h=>Bank.ratio.inj h⟩,fun _=>Equiv.refl Bool⟩
def chooseSlot : ChooseWord.Bank→Bank
  | .flag=>.ratio .out | .old=>.old | .fresh=>.fresh | .reverse=>.reverse | .out=>.out
def chooseLayout : Layout ChooseWord.Alphabet Alphabet :=
  ⟨⟨chooseSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩

def machine : Phase→Stmt
  | .ratio p=>relocate ratioLayout Phase.ratio (fun _=>.choose .choose) (RatioCompare.machine p)
  | .choose p=>relocate chooseLayout Phase.choose (fun _=>.done) (ChooseWord.machine p)
  | .done=>.halt

def owners (r:∀ k,List (RatioCompare.Alphabet k)) (old fresh rev out:List Bool) :
    ∀k:Bank,List (Alphabet k)
  | .ratio k=>r k | .old=>old | .fresh=>fresh | .reverse=>rev | .out=>out

def input (w a b c d:ℕ) (old fresh:List Bool):Cfg :=
  let r:=RatioCompare.input w a b c d
  ⟨r.l.map Phase.ratio,r.var,owners r.stk old fresh [] []⟩

def terminalOwners (w a b c d:ℕ) (old fresh:List Bool):∀ k:Bank,List (Alphabet k) :=
  owners (Function.update (RatioCompare.terminalOwners w a b c d (decide (a*d≤c*b))) .out [])
    [] [] [] (if a*d≤c*b then old else fresh)

def stepClock (w:ℕ) (old fresh:List Bool):ℕ:=40*w^2+40*w+21+2*(old.length+fresh.length)

theorem stack_calls (p:Phase):stackCalls (machine p)≤3 := by
  cases p with
  | ratio p=>rw [machine,relocate_calls];exact RatioCompare.stack_calls p
  | choose p=>rw [machine,relocate_calls];exact (ChooseWord.stack_calls p).trans (by decide)
  | done=>decide

theorem encoded_best_step (w a b c d:ℕ) (old fresh:List Bool)
    (ha:a<2^w) (hb:b<2^w) (hc:c<2^w) (hd:d<2^w)
    (had:a*d<2^w) (hcb:c*b<2^w) :
    ∃ n≤stepClock w old fresh,Ticks (TM2.step machine) n (input w a b c d old fresh)
      ⟨none,none,terminalOwners w a b c d old fresh⟩ := by
  let flag:=decide (a*d≤c*b)
  let R:=RatioCompare.terminalOwners w a b c d flag
  obtain ⟨n,hn,hr⟩:=RatioCompare.encoded_ratio w a b c d ha hb hc hd had hcb
  have hrel:Related ratioLayout Phase.ratio (fun _=>.choose .choose)
      (RatioCompare.input w a b c d) (input w a b c d old fresh) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change ((RatioCompare.input w a b c d).stk k).map id=_
    simp
  obtain ⟨s,hs,hv,hf⟩:=halt_to_next ratioLayout Phase.ratio (fun _=>.choose .choose)
    RatioCompare.machine machine (fun _=>rfl) hr hrel
  have he:s=owners R old fresh [] [] := by
    funext k
    cases k with
    | ratio k=>
      have hh:=congrFun hv k
      change (s (.ratio k)).map id=R k at hh
      simpa [owners] using hh
    | old=>exact hf _ (by intro j h;cases h)
    | fresh=>exact hf _ (by intro j h;cases h)
    | reverse=>exact hf _ (by intro j h;cases h)
    | out=>exact hf _ (by intro j h;cases h)
  rw [he] at hs
  obtain ⟨m,hm,hchoose⟩:=ChooseWord.encoded_choose flag old fresh none
  have hrelc:Related chooseLayout Phase.choose (fun _=>.done)
      (ChooseWord.cfg (some .choose) none [flag] old fresh [] [])
      ⟨some (.choose .choose),none,owners R old fresh [] []⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> simp [project,chooseLayout,chooseSlot,ChooseWord.cfg,ChooseWord.owners,owners,R,RatioCompare.terminalOwners,RatioCompare.owners]
  obtain ⟨t,ht,hcv,hcf⟩:=halt_to_next chooseLayout Phase.choose (fun _=>.done)
    ChooseWord.machine machine (fun _=>rfl) hchoose hrelc
  have ht':t=terminalOwners w a b c d old fresh := by
    funext k
    cases k with
    | ratio k=>
      by_cases hk:k=.out
      · subst k
        have hh:=congrFun hcv ChooseWord.Bank.flag
        simpa [project,chooseLayout,chooseSlot,ChooseWord.cfg,ChooseWord.owners,owners,terminalOwners,Function.update] using hh
      · have hh:=hcf (.ratio k) (by intro j;cases j <;> simp [chooseLayout,chooseSlot,hk])
        simpa [terminalOwners,R,flag,owners,Function.update_of_ne hk] using hh
    | old=>
      have hh:=congrFun hcv ChooseWord.Bank.old
      simpa [project,chooseLayout,chooseSlot,ChooseWord.cfg,ChooseWord.owners,terminalOwners,owners] using hh
    | fresh=>
      have hh:=congrFun hcv ChooseWord.Bank.fresh
      simpa [project,chooseLayout,chooseSlot,ChooseWord.cfg,ChooseWord.owners,terminalOwners,owners] using hh
    | reverse=>
      have hh:=congrFun hcv ChooseWord.Bank.reverse
      simpa [project,chooseLayout,chooseSlot,ChooseWord.cfg,ChooseWord.owners,terminalOwners,owners] using hh
    | out=>
      have hh:=congrFun hcv ChooseWord.Bank.out
      simpa [project,chooseLayout,chooseSlot,ChooseWord.cfg,ChooseWord.owners,terminalOwners,owners,flag] using hh
  rw [ht'] at ht
  have hh:TM2.step machine ⟨some .done,none,terminalOwners w a b c d old fresh⟩=
      some ⟨none,none,terminalOwners w a b c d old fresh⟩ := rfl
  exact ⟨_,by unfold stepClock;omega,ticks_join (ticks_join hs ht) (ticks_one hh)⟩

def inputCapacity (w:ℕ) (old fresh:List Bool):ℕ:=w+old.length+fresh.length

theorem input_bound (w a b c d:ℕ) (old fresh:List Bool) :
    Bounded (input w a b c d old fresh).stk (inputCapacity w old fresh) := by
  intro k
  cases k with
  | ratio j=>
    cases j with
    | mul side k=>
      cases side <;> cases k with
      | inner k=>cases k <;> simp [input,owners,RatioCompare.input,RatioCompare.owners,RatioCompare.mulStart,
          MultiplicationTM2.bank,MultiplicationMachine.start,MultiplicationMachine.cleanInner,AdditionTM2.bank,inputCapacity]
      | multiplier | factor =>
        simp [input,owners,RatioCompare.input,RatioCompare.owners,RatioCompare.mulStart,MultiplicationTM2.bank,
          MultiplicationMachine.start,inputCapacity,bits_length]
        omega
      | _=>simp [input,owners,RatioCompare.input,RatioCompare.owners,RatioCompare.mulStart,MultiplicationTM2.bank,
          MultiplicationMachine.start,inputCapacity]
    | _=>simp [input,owners,RatioCompare.input,RatioCompare.owners,inputCapacity]
  | old=>simp [input,owners,inputCapacity];omega
  | _=>simp [input,owners,inputCapacity]

def ordinaryClock (w:ℕ) (old fresh:List Bool):ℕ:=
  let t:=stepClock w old fresh
  t*(1+3*(2*(inputCapacity w old fresh+t*3)+3))

theorem encoded_best_step_one_tape (w a b c d:ℕ) (old fresh:List Bool)
    (ha:a<2^w) (hb:b<2^w) (hc:c<2^w) (hd:d<2^w)
    (had:a*d<2^w) (hcb:c*b<2^w) :
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock w old fresh,
      TrCfg (⟨none,none,terminalOwners w a b c d old fresh⟩ : Cfg) z ∧
      Ticks (TM1.step (tr machine)) t
        (packedTape (inputCapacity w old fresh) (input w a b c d old fresh)) z := by
  obtain ⟨n,hn,ht⟩:=encoded_best_step w a b c d old fresh ha hb hc hd had hcb
  have hB:=input_bound w a b c d old fresh
  obtain ⟨z,t,hclock,hrel,htr⟩:=translate_run machine ht (packedTape_related _ _ hB) _ 3 hB stack_calls
  refine ⟨z,t,hclock.trans ?_,hrel,htr⟩
  unfold ordinaryClock
  exact Nat.mul_le_mul hn (by omega)

end SharpSparseBases.Algorithm.Binary.BestStep
