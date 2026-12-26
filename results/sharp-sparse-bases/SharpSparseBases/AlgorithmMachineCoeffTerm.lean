module
public import SharpSparseBases.AlgorithmMachineMulAddTape
public import SharpSparseBases.AlgorithmCoefficientRow

/-! # One actual coefficient recurrence term from a physical previous row
The lookup output bank aliases the multiplication factor. No free
copy or value re-encoding occurs at the handoff. Input addressing tokens
are explicitly present; their generation is not included in this stage. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CoeffTerm
open Turing
open ConditionalTM2 (Ticks ticks_join)
open CountedStackCompiler StackLinker

inductive Bank | mulAdd (b : MulAdd.Bank) | row | skip | width | work | reversed
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | read (p : RowLookup.Phase) | compute (p : MulAdd.Phase) | done
deriving DecidableEq, Repr
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def readSlot : RowLookup.Bank→Bank
  | .data=>.row | .skip=>.skip | .width=>.width | .work=>.work
  | .reversed=>.reversed | .out=>.mulAdd (.mul .factor)

def readLayout : Layout RowLookup.Alphabet Alphabet :=
  ⟨⟨readSlot,by intro k l h; cases k <;> cases l <;> first | rfl | cases h⟩,
    fun _=>Equiv.refl Bool⟩

def calcLayout : Layout MulAdd.Alphabet Alphabet :=
  ⟨⟨Bank.mulAdd,fun _ _ h=>Bank.mulAdd.inj h⟩,fun _=>Equiv.refl Bool⟩

def calcStart : Phase := .compute (.mul (.initRead,.done))

def machine : Phase→Stmt
  | .read p=>relocate readLayout Phase.read (fun _=>calcStart) (RowLookup.machine p)
  | .compute p=>relocate calcLayout Phase.compute (fun _=>.done) (MulAdd.machine p)
  | .done=>.halt

def owners (values : ∀ b,List (MulAdd.Alphabet b)) (row skip width work reversed : List Bool) :
    ∀ b : Bank,List (Alphabet b)
  | .mulAdd b=>values b | .row=>row | .skip=>skip | .width=>width
  | .work=>work | .reversed=>reversed

def input (w c a : ℕ) (pre word tail : List Bool) : Cfg :=
  let s:= (MulAdd.input w c 0 a).stk
  let emptyFactor := Function.update s (MulAdd.Bank.mul MultiplicationTM2.Bank.factor) []
  ⟨some (.read .seek),none,
    owners emptyFactor (pre++word++tail) (RowLookup.tokens pre.length) (RowLookup.tokens word.length) [] []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | read p=>rw [machine,relocate_calls]; exact RowLookup.stack_calls p
  | compute p=>rw [machine,relocate_calls]; exact (MulAdd.stack_calls p).trans (by decide)
  | done=>decide

theorem coefficient_term (w c a v : ℕ) (hc : c<2^w) (hv : v<2^w)
    (h : c*v+a<2^w) (pre tail : List Bool) :
    ∃ n≤2*pre.length+20*w^2+29*w+17,∃ r s,
      Ticks (TM2.step machine) n (input w c a pre (bits w v) tail) ⟨none,r,s⟩ ∧
      s (.mulAdd .result)=bits w (c*v+a) ∧ s .row=pre++bits w v++tail := by
  let start:=input w c a pre (bits w v) tail
  have hread:=RowLookup.lookup_run pre (bits w v) tail
  have hr : Related readLayout Phase.read (fun _=>calcStart)
      (RowLookup.input pre (bits w v) tail) start := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> simp [project,readLayout,readSlot,start,input,owners,RowLookup.input,
      RowLookup.cfg,RowLookup.owners,Function.update]
  obtain ⟨t,ht,hview,hframe⟩:=halt_to_next readLayout Phase.read (fun _=>calcStart)
    RowLookup.machine machine (fun _=>rfl) hread hr
  have hf : t (.mulAdd (.mul .factor))=bits w v := by
    have he:=congrFun hview RowLookup.Bank.out
    change (t (.mulAdd (.mul .factor))).map id=bits w v at he
    simpa using he
  have hrow : t .row=pre++bits w v++tail := by
    have he:=congrFun hview RowLookup.Bank.data
    change (t .row).map id=pre++bits w v++tail at he
    simpa using he
  have hcalcFrame (k : MulAdd.Bank) (hk : k≠.mul .factor) :
      t (.mulAdd k)=start.stk (.mulAdd k) := by
    apply hframe
    intro j
    cases j with
    | out=>exact fun he=>hk (Bank.mulAdd.inj he)
    | _=>intro he;cases he
  obtain ⟨m,hm,r,s,hs,hresult⟩:=MulAdd.multiply_accumulate w c v a hc hv h
  have hrel : Related calcLayout Phase.compute (fun _=>.done)
      (MulAdd.input w c v a) ⟨some calcStart,none,t⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (t (.mulAdd k)).map id=(MulAdd.input w c v a).stk k
    rw [List.map_id_fun]
    by_cases hk : k=.mul .factor
    · subst k
      exact hf
    · rw [hcalcFrame k hk]
      change Function.update (MulAdd.input w c 0 a).stk (.mul .factor) [] k=_
      rw [Function.update_of_ne hk]
      cases k with
      | mul b=>cases b <;> first | rfl | contradiction
      | _=>rfl
  obtain ⟨u,hu,hout,hfr⟩:=halt_to_next calcLayout Phase.compute (fun _=>.done)
    MulAdd.machine machine (fun _=>rfl) hs hrel
  have hlast : TM2.step machine ⟨some .done,r,u⟩=some ⟨none,r,u⟩ := rfl
  have hresult' : u (.mulAdd .result)=bits w (c*v+a) := by
    have he:=congrFun hout MulAdd.Bank.result
    change (u (.mulAdd .result)).map id=s .result at he
    simpa [hresult] using he
  refine ⟨_,?_,r,u,ticks_join (ticks_join ht hu) (ConditionalTM2.ticks_one hlast),hresult',?_⟩
  · simp only [bits_length]
    omega
  · exact (hfr .row (by intro k;change Bank.row≠Bank.mulAdd k;intro he;cases he)).trans hrow

end SharpSparseBases.Algorithm.Binary.CoeffTerm
