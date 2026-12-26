module
public import SharpSparseBases.AlgorithmMachinePivotCoverageStep
public import SharpSparseBases.AlgorithmMachineLookup
public import SharpSparseBases.AlgorithmMachineCopyWord
import Mathlib.Tactic
/-! Actual per-target coverage update with original already-covered mask.
Read the literal target membership bit by paid lookup, preserve U and
index. When already covered, the actual miss numerator is discarded and
a width-matched zero word is copied; otherwise use the computed miss
numerator. Copy the shared power and physically subtract/add. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotCoverageChoose
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | read (b:RowLookup.Bank) | step (b:PivotCoverageStep.Bank) | index | zero | power | saved | rev
deriving DecidableEq, Repr, Fintype
inductive Phase | index (p:CopyWord.Phase) | width | read (p:RowLookup.Phase) | dispatch
  | clear | zero (p:CopyWord.Phase) | power (p:CopyWord.Phase) | step (p:PivotCoverageStep.Phase) | done
deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
inductive CopyWhich | index | zero | power deriving DecidableEq, Repr
def source:CopyWhich→Bank | .index=>.index | .zero=>.zero | .power=>.power
def destination:CopyWhich→Bank | .index=>.read .skip | .zero=>.step .miss | .power=>.step .power
def copySlot (c:CopyWhich):CopyWord.Bank→Bank
  | .source=>source c | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>destination c
def copyLayout (c:CopyWhich):Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot c,by intro a b h;cases c <;> cases a <;> cases b <;> simp_all [copySlot,source,destination]⟩,fun _=>Equiv.refl Bool⟩
def readLayout:Layout RowLookup.Alphabet Alphabet:=
  ⟨⟨Bank.read,fun _ _ h=>Bank.read.inj h⟩,fun _=>Equiv.refl Bool⟩
def stepLayout:Layout PivotCoverageStep.Alphabet Alphabet:=
  ⟨⟨Bank.step,fun _ _ h=>Bank.step.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .index p=>relocate (copyLayout .index) Phase.index (fun _=>.width) (CopyWord.machine p)
  | .width=>.push (.read .width) (fun _=>false) (.goto fun _=>.read .seek)
  | .read p=>relocate readLayout Phase.read (fun _=>.dispatch) (RowLookup.machine p)
  | .dispatch=>.pop (.read .out) (fun _ b=>b) (.branch (fun b=>b.getD false) (.goto fun _=>.clear)
      (.load (fun _=>none) (.goto fun _=>.power (.read false))))
  | .clear=>.pop (.step .miss) (fun _ b=>b) (.branch Option.isSome (.goto fun _=>.clear) (.goto fun _=>.zero (.read false)))
  | .zero p=>relocate (copyLayout .zero) Phase.zero (fun _=>.power (.read false)) (CopyWord.machine p)
  | .power p=>relocate (copyLayout .power) Phase.power (fun _=>.step (.pair false .first)) (CopyWord.machine p)
  | .step p=>relocate stepLayout Phase.step (fun _=>.done) (PivotCoverageStep.machine p)
  | .done=>.halt
def owners (U index zero power skip width ub powerCopy miss total result:List Bool):Bank→List Bool
  | .read b=>RowLookup.owners U skip width [] [] ub b
  | .step b=>PivotCoverageStep.owners powerCopy miss total [] [] [] result b
  | .index=>index | .zero=>zero | .power=>power | _=>[]
def cfg (q:Option Phase) (v:Register) (U index zero power skip width ub powerCopy miss total result:List Bool):Cfg:=
  ⟨q,v,owners U index zero power skip width ub powerCopy miss total result⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | read p=>rw [machine,relocate_calls];exact RowLookup.stack_calls p
  | index p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | zero p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | power p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | step p=>rw [machine,relocate_calls];exact (PivotCoverageStep.stack_calls p).trans (by decide)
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

theorem indexRun (U index zero power miss total:List Bool):
    Ticks (TM2.step machine) (3*index.length+4)
      (cfg (some (.index (.read false))) none U index zero power [] [] [] [] miss total [])
      (cfg (some .width) none U index zero power index [] [] [] miss total []):=by
  apply liftExact (copyLayout .index) Phase.index (fun _=>.width) CopyWord.machine (fun _=>rfl) (CopyWord.encoded_forward_copy index none)
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj;cases j with
    | read b=>cases b <;> first | rfl | exact (hj .forwardCopy rfl).elim
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem widthStep (U index zero power miss total:List Bool):
    TM2.step machine (cfg (some .width) none U index zero power index [] [] [] miss total [])=
      some (cfg (some (.read .seek)) none U index zero power index [false] [] [] miss total []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,RowLookup.owners,Function.update]
  funext k;cases k with | read b=>cases b <;> rfl | _=>rfl

theorem readRun (pre tail zero power miss total:List Bool) (b:Bool):
    let U:=pre++[b]++tail
    let index:=RowLookup.tokens pre.length
    Ticks (TM2.step machine) (2*pre.length+8)
      (cfg (some (.read .seek)) none U index zero power index [false] [] [] miss total [])
      (cfg (some .dispatch) none U index zero power [] [] [b] [] miss total []):=by
  intro U index
  have h:=RowLookup.lookup_run pre [b] tail
  simp only [List.length_cons,List.length_nil] at h
  apply liftExact readLayout Phase.read (fun _=>.dispatch) RowLookup.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with | read b=>exact (hj b rfl).elim | _=>rfl

set_option linter.unusedSimpArgs false in
theorem dispatchStep (U index zero power miss total:List Bool) (b:Bool):
    TM2.step machine (cfg (some .dispatch) none U index zero power [] [] [b] [] miss total [])=
      some (cfg (some (if b then .clear else .power (.read false))) (if b then some true else none) U index zero power [] [] [] [] miss total []):=by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,RowLookup.owners,Function.update]
  all_goals funext k;cases k with | read b=>cases b <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
theorem clearRun (U index zero power miss total:List Bool) (v:Register):
    Ticks (TM2.step machine) (miss.length+1)
      (cfg (some .clear) v U index zero power [] [] [] [] miss total [])
      (cfg (some (.zero (.read false))) none U index zero power [] [] [] [] [] total []):=by
  induction miss generalizing v with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,PivotCoverageStep.owners]
  | cons x miss ih=>
    have h:TM2.step machine (cfg (some .clear) v U index zero power [] [] [] [] (x::miss) total [])=
      some (cfg (some .clear) (some x) U index zero power [] [] [] [] miss total []):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,PivotCoverageStep.owners,Function.update]
      funext k;cases k with
      | step b=>cases b with
        | sub b=>cases b <;> rfl
        | add b=>cases b <;> rfl
        | _=>rfl
      | read b=>cases b <;> rfl
      | _=>rfl
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one h) (ih (some x))

theorem zeroRun (U index zero power total:List Bool):
    Ticks (TM2.step machine) (3*zero.length+4)
      (cfg (some (.zero (.read false))) none U index zero power [] [] [] [] [] total [])
      (cfg (some (.power (.read false))) none U index zero power [] [] [] [] zero total []):=by
  apply liftExact (copyLayout .zero) Phase.zero (fun _=>.power (.read false)) CopyWord.machine (fun _=>rfl) (CopyWord.encoded_forward_copy zero none)
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with
    | step b=>cases b with
      | miss=>exact (hj .forwardCopy rfl).elim
      | sub b=>cases b <;> rfl
      | add b=>cases b <;> rfl
      | _=>rfl
    | _=>rfl

theorem powerRun (U index zero power miss total:List Bool):
    Ticks (TM2.step machine) (3*power.length+4)
      (cfg (some (.power (.read false))) none U index zero power [] [] [] [] miss total [])
      (cfg (some (.step (.pair false .first))) none U index zero power [] [] [] power miss total []):=by
  apply liftExact (copyLayout .power) Phase.power (fun _=>.step (.pair false .first)) CopyWord.machine (fun _=>rfl) (CopyWord.encoded_forward_copy power none)
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with
    | step b=>cases b with
      | power=>exact (hj .forwardCopy rfl).elim
      | sub b=>cases b <;> rfl
      | add b=>cases b <;> rfl
      | _=>rfl
    | _=>rfl

theorem stepRun (U index zero:List Bool) (w power miss total:ℕ) (hm:miss≤power) (hp:power<2^w) (hf:total+(power-miss)<2^w):
    ∃n≤20*w+15,∃v,Ticks (TM2.step machine) n
      (cfg (some (.step (.pair false .first))) none U index zero (bits w power) [] [] [] (bits w power) (bits w miss) (bits w total) [])
      (cfg (some .done) v U index zero (bits w power) [] [] [] [] [] [] (bits w (total+(power-miss)))):=by
  obtain ⟨n,hn,v,hr⟩:=PivotCoverageStep.encoded_step w power miss total hm hp hf
  refine ⟨n,hn,v,?_⟩
  apply liftExact stepLayout Phase.step (fun _=>.done) PivotCoverageStep.machine (fun _=>rfl) hr
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];rfl
  · funext b;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with | step b=>exact (hj b rfl).elim | _=>rfl

theorem encoded_update (pre tail:List Bool) (b:Bool) (w power miss total:ℕ) (hm:miss≤power) (hp:power<2^w)
    (hf:total+(power-(if b then 0 else miss))<2^w):
    let U:=pre++[b]++tail
    let index:=RowLookup.tokens pre.length
    let zero:=bits w 0
    ∃n≤5*pre.length+27*w+40,∃v,Ticks (TM2.step machine) n
      (cfg (some (.index (.read false))) none U index zero (bits w power) [] [] [] [] (bits w miss) (bits w total) [])
      (cfg none v U index zero (bits w power) [] [] [] [] [] [] (bits w (total+(power-(if b then 0 else miss))))) :=by
  intro U index zero
  have h1:=indexRun U index zero (bits w power) (bits w miss) (bits w total)
  have h2:=ticks_one (widthStep U index zero (bits w power) (bits w miss) (bits w total))
  have h3:=readRun pre tail zero (bits w power) (bits w miss) (bits w total) b
  have h4:=ticks_one (dispatchStep U index zero (bits w power) (bits w miss) (bits w total) b)
  cases b with
  | false=>
    simp only [Bool.false_eq_true,ite_false] at hf h4 ⊢
    have h5:=powerRun U index zero (bits w power) (bits w miss) (bits w total)
    obtain ⟨n,hn,v,h6⟩:=stepRun U index zero w power miss total hm hp hf
    have h7:TM2.step machine (cfg (some .done) v U index zero (bits w power) [] [] [] [] [] [] (bits w (total+(power-miss))))=
      some (cfg none v U index zero (bits w power) [] [] [] [] [] [] (bits w (total+(power-miss)))):=rfl
    refine ⟨_,?_,v,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6) (ticks_one h7)⟩
    simp [index,RowLookup.tokens,bits_length];omega
  | true=>
    simp only [ite_true] at hf h4 ⊢
    have h5:=clearRun U index zero (bits w power) (bits w miss) (bits w total) (some true)
    have h6:=zeroRun U index zero (bits w power) (bits w total)
    have h7:=powerRun U index zero (bits w power) zero (bits w total)
    obtain ⟨n,hn,v,h8⟩:=stepRun U index zero w power 0 total (by omega) hp hf
    have h9:TM2.step machine (cfg (some .done) v U index zero (bits w power) [] [] [] [] [] [] (bits w (total+(power-0))))=
      some (cfg none v U index zero (bits w power) [] [] [] [] [] [] (bits w (total+(power-0)))):=rfl
    refine ⟨_,?_,v,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6) h7) h8) (ticks_one h9)⟩
    simp [index,RowLookup.tokens,zero,bits_length];omega
end SharpSparseBases.Algorithm.Binary.PivotCoverageChoose
