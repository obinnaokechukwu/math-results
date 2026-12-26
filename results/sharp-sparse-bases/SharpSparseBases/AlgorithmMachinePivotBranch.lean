module
public import SharpSparseBases.AlgorithmMachineRatioPreserve
public import SharpSparseBases.AlgorithmMachineWordNonzero
public import SharpSparseBases.AlgorithmMachinePivotInteger
import Mathlib.Tactic
/-! Actual branch comparison on integer numerators. The positive coverage
guard reads every actual bit, restores the coverage word, and retains
only its Boolean flag in finite control. The real ratio comparison
computes both cross products and tests their order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotBranch
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | ratio (b:RatioPreserve.Bank) | saved | out deriving DecidableEq, Repr, Fintype
inductive Phase | positive (p:WordNonzero.Phase) | beginRatio (pos:Bool) | ratio (pos:Bool) (p:RatioPreserve.Phase)
  | finish (pos:Bool) | done deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def nzSlot:WordNonzero.Bank→Bank | .word=>.ratio (.arg .b) | .saved=>.saved
def nzLayout:Layout WordNonzero.Alphabet Alphabet:=
  ⟨⟨nzSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def ratioLayout:Layout RatioPreserve.Alphabet Alphabet:=⟨⟨Bank.ratio,fun _ _ h=>Bank.ratio.inj h⟩,fun _=>Equiv.refl Bool⟩
def nzFinish (r:Register):Phase:=.beginRatio (r.getD false)
def machine:Phase→Stmt
  | .positive p=>relocate nzLayout Phase.positive nzFinish (WordNonzero.machine p)
  | .beginRatio b=>.load (fun _=>none) (.goto fun _=>.ratio b (.copy .a (.read true)))
  | .ratio b p=>relocate ratioLayout (Phase.ratio b) (fun _=>.finish b) (RatioPreserve.machine p)
  | .finish b=>.pop (.ratio (.ratio .out)) (fun _ r=>r) (.push .out (fun r=>b&&r.getD false) (.goto fun _=>.done))
  | .done=>.halt
def owners (r:RatioPreserve.Bank→List Bool) (out:List Bool):Bank→List Bool
  | .ratio k=>r k | .saved=>[] | .out=>out
def cfg (q:Option Phase) (v:Register) (r:RatioPreserve.Bank→List Bool) (out:List Bool):Cfg:=⟨q,v,owners r out⟩
theorem stack_calls (q:Phase):stackCalls (machine q)≤3:=by
  cases q with
  | positive p=>rw [machine,relocate_calls];exact (WordNonzero.stack_calls p).trans (by decide)
  | ratio b p=>rw [machine,relocate_calls];exact RatioPreserve.stack_calls p
  | beginRatio b=>cases b <;> decide
  | finish b=>cases b <;> decide
  | done=>decide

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

theorem positiveRun (w a b c d:ℕ) (hb:b<2^w):
    Ticks (TM2.step machine) (2*w+3)
      (cfg (some (.positive (.scan false))) none (RatioPreserve.input w a b c d).stk [])
      (cfg (some (.beginRatio (decide (0<b)))) (some (decide (0<b))) (RatioPreserve.input w a b c d).stk []):=by
  have h:=WordNonzero.encoded (bits w b) none
  rw [bits_length] at h
  have hbool: (bits w b).any id=decide (0<b):=by
    have H:∀xs:List Bool,xs.any id=decide (0<value xs):=by
      intro xs;induction xs with
      | nil=>rfl
      | cons x xs ih=>cases x <;> simp [List.any_cons,value,ih]
    rw [H,value_bits hb]
  rw [hbool] at h
  apply liftExact nzLayout Phase.positive nzFinish WordNonzero.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;rfl

theorem ratioRun (pos:Bool) (w a b c d:ℕ) (ha:a<2^w) (hb:b<2^w) (hc:c<2^w) (hd:d<2^w)
    (had:a*d<2^w) (hcb:c*b<2^w):
    let r:=RatioPreserve.owners (bits w a) (bits w b) (bits w c) (bits w d)
      (RatioCompare.terminalOwners w a b c d (decide (a*d≤c*b))) [] []
    ∃n≤40*w^2+52*w+32,Ticks (TM2.step machine) n
      (cfg (some (.ratio pos (.copy .a (.read true)))) none (RatioPreserve.input w a b c d).stk [])
      (cfg (some (.finish pos)) none r []):=by
  intro r
  obtain ⟨n,hn,hr⟩:=RatioPreserve.encoded_preserved_ratio w a b c d ha hb hc hd had hcb
  refine ⟨n,hn,?_⟩
  apply liftExact ratioLayout (Phase.ratio pos) (fun _=>.finish pos) RatioPreserve.machine (fun _=>rfl) hr
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl
  · funext k;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with | ratio b=>exact (hj b rfl).elim | _=>rfl

theorem finishStep (pos cmp:Bool) (r:RatioPreserve.Bank→List Bool)
    (hr:r (.ratio .out)=[cmp]):
    TM2.step machine (cfg (some (.finish pos)) none r [])=
      some (cfg (some .done) (some cmp) (Function.update r (.ratio .out) []) [pos&&cmp]):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,hr,Function.update]
  funext k;cases k with
  | ratio b=>by_cases h:b=.ratio .out <;> simp [h,Function.update,owners]
  | _=>rfl

theorem encoded_branch (w a b c d:ℕ) (ha:a<2^w) (hb:b<2^w) (hc:c<2^w) (hd:d<2^w)
    (had:a*d<2^w) (hcb:c*b<2^w):
    ∃n≤40*w^2+54*w+38,∃s,Ticks (TM2.step machine) n
      (cfg (some (.positive (.scan false))) none (RatioPreserve.input w a b c d).stk [])
      s ∧ s.l=none ∧ s.stk .out=[decide (0<b ∧ a*d≤c*b)]:=by
  let pos:=decide (0<b)
  let cmp:=decide (a*d≤c*b)
  let r:=RatioPreserve.owners (bits w a) (bits w b) (bits w c) (bits w d)
      (RatioCompare.terminalOwners w a b c d cmp) [] []
  have h1:=positiveRun w a b c d hb
  have h2:TM2.step machine (cfg (some (.beginRatio pos)) (some pos) (RatioPreserve.input w a b c d).stk [])=
    some (cfg (some (.ratio pos (.copy .a (.read true)))) none (RatioPreserve.input w a b c d).stk []):=rfl
  obtain ⟨n,hn,h3⟩:=ratioRun pos w a b c d ha hb hc hd had hcb
  have h4:=ticks_one (finishStep pos cmp r (by rfl))
  have h5:TM2.step machine (cfg (some .done) (some cmp) (Function.update r (.ratio .out) []) [pos&&cmp])=
    some (cfg none (some cmp) (Function.update r (.ratio .out) []) [pos&&cmp]):=rfl
  refine ⟨_,by omega,_,ticks_join (ticks_join (ticks_join (ticks_join h1 (ticks_one h2)) h3) h4) (ticks_one h5),rfl,?_⟩
  simp [cfg,owners,pos,cmp]

theorem encoded_choose {C:ℕ} (w s B W:ℕ) (U M:Finset (Fin C)) (ms:List (Finset (Fin C)))
    (ha:PivotInteger.costNum s (B+W) W ms.length<2^w)
    (hb:PivotInteger.coverageNum s (U∪M) ms<2^w)
    (hc:s*PivotInteger.costNum s B W (M::ms).length<2^w)
    (hd:PivotInteger.coverageNum s U (M::ms)<2^w)
    (had:PivotInteger.costNum s (B+W) W ms.length*PivotInteger.coverageNum s U (M::ms)<2^w)
    (hcb:s*PivotInteger.costNum s B W (M::ms).length*PivotInteger.coverageNum s (U∪M) ms<2^w):
    let a:=PivotInteger.costNum s (B+W) W ms.length
    let b:=PivotInteger.coverageNum s (U∪M) ms
    let c:=s*PivotInteger.costNum s B W (M::ms).length
    let d:=PivotInteger.coverageNum s U (M::ms)
    ∃n≤40*w^2+54*w+38,∃out,Ticks (TM2.step machine) n
      (cfg (some (.positive (.scan false))) none (RatioPreserve.input w a b c d).stk [])
      out ∧ out.l=none ∧ out.stk .out=[PivotInteger.choose s B W U M ms]:=by
  intro a b c d
  obtain ⟨n,hn,out,hr,hl,ho⟩:=encoded_branch w a b c d ha hb hc hd had hcb
  refine ⟨n,hn,out,hr,hl,?_⟩
  rw [ho]
  simp [a,b,c,d,PivotInteger.choose,Nat.mul_assoc]

end SharpSparseBases.Algorithm.Binary.PivotBranch
