module
public import SharpSparseBases.AlgorithmMachineBaseFactor
public import SharpSparseBases.AlgorithmClearedScore

/-! # Actual complete DP and one coefficient extraction.
Given the raw degree-address stream, physical unary table cardinality
and width, and an explicit unary final degree offset, the same real
numeric DP builds its base row from zero, performs all updates and
reads the requested coefficient from its actual final table. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CountCoefficient
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open StackLinker CountedStackCompiler

abbrev Bank := BaseFactor.Bank ⊕ RowLookup.Bank
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | dp (p : BaseFactor.Phase) | reset | read (p : RowLookup.Phase) | done
deriving DecidableEq, Repr
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def dpLayout : Layout BaseFactor.Alphabet Alphabet :=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def readSlot : RowLookup.Bank→Bank
  | .data=>.inl (.inl FactorBridge.rowBank)
  | k=>.inr k
def readLayout : Layout RowLookup.Alphabet Alphabet :=
  ⟨⟨readSlot,by intro a b h;cases a <;> cases b <;> simp_all [readSlot,FactorBridge.rowBank]⟩,
    fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .dp p=>relocate dpLayout Phase.dp (fun _=>.reset) (BaseFactor.machine p)
  | .reset=>.load (fun _=>none) (.goto fun _=>.read .seek)
  | .read p=>relocate readLayout Phase.read (fun _=>.done) (RowLookup.machine p)
  | .done=>.halt
def owners (s : ∀ b,List (BaseFactor.Alphabet b)) (sk wi word : List Bool) :
    ∀ b,List (Alphabet b)
  | .inl b=>s b
  | .inr b=>RowLookup.owners [] sk wi [] [] word b
def input (D w off : ℕ) (wire : List Bool) : Cfg :=
  ⟨some (.dp (.base .next)),none,
    owners (BaseFactor.input D w wire).stk (RowLookup.tokens off) (RowLookup.tokens w) []⟩
def output (w : ℕ) (row word : List Bool) : Cfg :=
  ⟨none,none,owners (BaseFactor.output w row).stk [] [] word⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | dp p=>rw [machine,relocate_calls];exact BaseFactor.stack_calls p
  | read p=>rw [machine,relocate_calls];exact RowLookup.stack_calls p
  | reset=>decide
  | done=>decide

theorem encoded (caps : Degree) (fs : List Factor) (T W M : ℕ)
    (hT : ∀ f∈fs,f.length≤2^T) (hW : ∀ f∈fs,∀ m∈f,m.2≤2^W)
    (hM : ∀ f∈fs,f.length≤M)
    (q : Degree) (s : CoeffLoop.Split) (hq : CoeffLoop.splitTable q (coefficientDP caps fs)=some s) :
    let w:=FactorLoop.commonWidth fs T W
    let D:=(degrees caps).length
    let off:=s.pre.length*w
    ∃ n≤D*(2*w+3)+FactorLoop.factorMajorant w D M fs.length+2*off+3*w+12,
      Ticks (TM2.step machine) n (input D w off (FactorLoop.rawDPWire w caps fs))
        (output w (encodeRow w (coefficientDP caps fs)) (bits w (lookup (coefficientDP caps fs) q))) := by
  intro w D off
  let wire:=FactorLoop.rawDPWire w caps fs
  let row:=encodeRow w (coefficientDP caps fs)
  let word:=bits w s.value
  let pre:=encodeRow w s.pre
  let post:=encodeRow w s.post
  obtain ⟨he,hl⟩:=CoeffLoop.splitTable_some q _ s hq
  have hrow:row=pre++word++post := by
    dsimp [row,pre,word,post]
    rw [he]; simp [encodeRow,List.append_assoc]
  have hpre:pre.length=off:=encodeRow_length _ _
  have hw:word.length=w:=bits_length _ _
  obtain ⟨n,hn,ht⟩:=BaseFactor.encoded caps fs T W M hT hW hM
  have hrel : Related dpLayout Phase.dp (fun _=>.reset)
      (BaseFactor.input D w wire) (input D w off wire) := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    change ((BaseFactor.input D w wire).stk b).map id=_
    simp
  obtain ⟨u,hu,hv,hf⟩:=halt_to_next dpLayout Phase.dp (fun _=>.reset)
    BaseFactor.machine machine (fun _=>rfl) ht hrel
  have hreset : TM2.step machine ⟨some .reset,some false,u⟩=
    some ⟨some (.read .seek),none,u⟩ := rfl
  have hp : ∀ b, u (.inl b)=(BaseFactor.output w row).stk b := by
    intro b
    have h:=congrFun hv b
    change (u (.inl b)).map id=(BaseFactor.output w row).stk b at h
    rw [List.map_id_fun] at h
    exact h
  have hf' : ∀ b, u (.inr b)=(input D w off wire).stk (.inr b) := by
    intro b
    exact hf (.inr b) (by intro k e;cases e)
  have hlk:=RowLookup.lookup_run pre word post
  have hrel' : Related readLayout Phase.read (fun _=>.done)
      (RowLookup.cfg (some .seek) none (pre++word++post) (RowLookup.tokens pre.length)
        (RowLookup.tokens word.length) [] [] []) ⟨some (.read .seek),none,u⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    cases b with
    | data=>
      change (u (.inl (.inl FactorBridge.rowBank))).map id=pre++word++post
      rw [List.map_id_fun,hp]
      exact hrow
    | _=>simp [project,readLayout,readSlot,hf',input,owners,RowLookup.cfg,RowLookup.owners,hpre,hw]
  obtain ⟨v,hv',hvView,hf''⟩:=halt_to_next readLayout Phase.read (fun _=>.done)
    RowLookup.machine machine (fun _=>rfl) hlk hrel'
  have hfinal : v=(output w row word).stk := by
    funext b
    cases b with
    | inl b=>
      by_cases hb : b=.inl FactorBridge.rowBank
      · subst b
        have h:=congrFun hvView RowLookup.Bank.data
        change (v (.inl (.inl FactorBridge.rowBank))).map id=pre++word++post at h
        rw [List.map_id_fun,←hrow] at h
        exact h
      · rw [hf'' (.inl b) (by intro k e;cases k <;> first | exact hb (Sum.inl.inj e) | cases e)]
        change u (.inl b)=_
        rw [hp]
        rfl
    | inr b=>
      by_cases hb : b=.data
      · subst b
        rw [hf'' (.inr .data) (by intro k e;cases k <;> cases e)]
        change u (.inr .data)=_
        rw [hf']
        rfl
      · have h:=congrFun hvView b
        have hslot : readSlot b=.inr b:=by cases b <;> first | rfl | contradiction
        change (v (readSlot b)).map id=RowLookup.owners (pre++word++post) [] [] [] [] word b at h
        rw [hslot,List.map_id_fun] at h
        cases b <;> first | contradiction | exact h
  have hhalt : TM2.step machine ⟨some .done,none,v⟩=some (output w row word) := by rw [hfinal];rfl
  rw [hl]
  refine ⟨n+1+(2*pre.length+3*word.length+5)+1,?_,ticks_join (ticks_join (ticks_join hu (ticks_one hreset)) hv') (ticks_one hhalt)⟩
  rw [hpre,hw]
  change n≤D*(2*w+3)+5+FactorLoop.factorMajorant w D M fs.length at hn
  omega

end SharpSparseBases.Algorithm.Binary.CountCoefficient
