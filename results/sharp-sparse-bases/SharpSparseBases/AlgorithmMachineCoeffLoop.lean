module
public import SharpSparseBases.AlgorithmMachineCoeffLoad

/-! # Actual repeated physically addressed coefficient-term scan
One frozen previous row stays live across every summand. The loader consumes
a finite stream of prepared unary addresses and binary coefficients.
Each term reads and restores the row, accumulates, drains its retained
factor, and physically transfers the sum to the next running owner.
The stream encoding/address construction is separate. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CoeffLoop
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker
abbrev Bank := CoeffLoad.Bank
abbrev Alphabet := CoeffLoad.Alphabet
abbrev Register := Option Bool
inductive Phase | load (p : CoeffLoad.Phase) | reset | term (p : CoeffTerm.Phase)
  | restart (p : CoeffRestart.Phase) | done
deriving DecidableEq, Repr
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def loadLayout : Layout CoeffLoad.Alphabet Alphabet :=
  ⟨Function.Embedding.refl _,fun _=>Equiv.refl Bool⟩
def coreLayout : Layout CoeffTerm.Alphabet Alphabet :=
  ⟨⟨CoeffLoad.Bank.core,fun _ _ h=>CoeffLoad.Bank.core.inj h⟩,fun _=>Equiv.refl Bool⟩
def loadFinish (r : Register) : Phase :=
  if r=some true then .reset else .done
def machine : Phase→Stmt
  | .load p=>relocate loadLayout Phase.load loadFinish (CoeffLoad.machine p)
  | .reset=>.load (fun _=>none) (.goto fun _=>.term (.read .seek))
  | .term p=>relocate coreLayout Phase.term (fun _=>.restart .drop) (CoeffTerm.machine p)
  | .restart p=>relocate coreLayout Phase.restart (fun _=>.load .next) (CoeffRestart.machine p)
  | .done=>.halt

def owners (core : ∀ b,List (CoeffTerm.Alphabet b)) (stream : List Bool) : ∀ k : Bank,List (Alphabet k)
  | .core k=>core k
  | .stream=>stream

structure TermSpec where
  pre : List Bool
  tail : List Bool
  coeff : ℕ
  readValue : ℕ

def TermSpec.Valid (w : ℕ) (row : List Bool) (q : TermSpec) : Prop :=
  row=q.pre++bits w q.readValue++q.tail ∧ q.coeff<2^w ∧ q.readValue<2^w

def encodedStream (w : ℕ) : List TermSpec→List Bool
  | []=>[false]
  | q::qs=>CoeffLoad.packet q.pre.length w (bits w q.coeff)++encodedStream w qs

def termSum (qs : List TermSpec) : ℕ := (qs.map fun q=>q.coeff*q.readValue).sum

def input (w a : ℕ) (row : List Bool) (qs : List TermSpec) : Cfg :=
  ⟨some (.load .next),none,owners
    (CoeffLoad.coreOwners row (bits w a) [] [] []) (encodedStream w qs)⟩

def output (row : List Bool) (w a : ℕ) : Cfg :=
  ⟨none,some false,owners (CoeffLoad.coreOwners row (bits w a) [] [] []) []⟩

def activeInput (w a : ℕ) (row : List Bool) (qs : List TermSpec) : Cfg := input w a row qs

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | load p=>rw [machine,relocate_calls]; exact (CoeffLoad.stack_calls p).trans (by decide)
  | reset=>decide
  | term p=>rw [machine,relocate_calls]; exact CoeffTerm.stack_calls p
  | restart p=>rw [machine,relocate_calls]; exact (CoeffRestart.stack_calls p).trans (by decide)
  | done=>decide

private theorem load_project (s : ∀ k,List (Alphabet k)) : project loadLayout s=s := by
  funext k
  change (s k).map id=_
  simp

private theorem core_project (s : ∀ k,List (Alphabet k)) (b : CoeffTerm.Bank) :
    project coreLayout s b=s (.core b) := by
  change (s (.core b)).map id=_
  simp

theorem prepared_owners (w c a v : ℕ) (pre tail : List Bool) :
    CoeffLoad.coreOwners (pre++bits w v++tail) (bits w a)
      (RowLookup.tokens pre.length) (RowLookup.tokens w) (bits w c).reverse =
      (CoeffTerm.input w c a pre (bits w v) tail).stk := by
  funext k
  cases k with
  | width=>simp [CoeffLoad.coreOwners,CoeffTerm.input,CoeffTerm.owners,bits_length]
  | mulAdd b=>
    cases b with
    | mul b=>
      cases b with
      | inner k=>cases k <;> rfl
      | _=>rfl
    | _=>rfl
  | _=>rfl

theorem restart_owners (row running : List Bool) :
    CoeffRestart.owners row [] [] [] running =
      CoeffLoad.coreOwners row running [] [] [] := by
  funext k
  cases k <;> first | rfl | (rename_i b;cases b <;> first | rfl | (rename_i j;cases j <;> rfl))

private theorem load_stage (w a : ℕ) (row : List Bool) (q : TermSpec) (qs : List TermSpec) :
    Ticks (TM2.step machine) (q.pre.length+3*w+5) (input w a row (q::qs))
      ⟨some .reset,some true,owners (CoeffLoad.coreOwners row (bits w a)
        (RowLookup.tokens q.pre.length) (RowLookup.tokens w) (bits w q.coeff).reverse)
        (encodedStream w qs)⟩ := by
  have h:=CoeffLoad.load_packet q.pre.length w (bits w q.coeff) row (bits w a) (encodedStream w qs) none
  have hrel : Related loadLayout Phase.load loadFinish
      (CoeffLoad.cfg (some .next) none row (bits w a) [] [] [] (encodedStream w (q::qs)))
      (input w a row (q::qs)) := by
    refine ⟨rfl,rfl,?_⟩
    rw [load_project]
    rfl
  obtain ⟨s,hs,hview,_⟩:=halt_to_next loadLayout Phase.load loadFinish
    CoeffLoad.machine machine (fun _=>rfl) h hrel
  rw [load_project] at hview
  rw [hview] at hs
  rw [show q.pre.length+3*w+5=q.pre.length+w+2*w+5 by omega]
  have he : CoeffLoad.owners row (bits w a) (RowLookup.tokens q.pre.length)
      (RowLookup.tokens w) (bits w q.coeff).reverse (encodedStream w qs) =
      owners (CoeffLoad.coreOwners row (bits w a) (RowLookup.tokens q.pre.length)
        (RowLookup.tokens w) (bits w q.coeff).reverse) (encodedStream w qs) := by
    funext k
    cases k <;> rfl
  simpa [loadFinish,CoeffLoad.cfg,bits_length,he] using hs

theorem one_term (w a : ℕ) (row : List Bool) (q : TermSpec) (qs : List TermSpec)
    (hq : q.Valid w row) (ha : q.coeff*q.readValue+a<2^w) :
    ∃ n≤3*row.length+20*w^2+35*w+27,
      Ticks (TM2.step machine) n (input w a row (q::qs))
        (input w (q.coeff*q.readValue+a) row qs) := by
  obtain ⟨hrow,hc,hv⟩:=hq
  let s:=owners (CoeffLoad.coreOwners row (bits w a) (RowLookup.tokens q.pre.length)
    (RowLookup.tokens w) (bits w q.coeff).reverse) (encodedStream w qs)
  have hload:=load_stage w a row q qs
  have hreset : TM2.step machine ⟨some .reset,some true,s⟩=
      some ⟨some (.term (.read .seek)),none,s⟩ := rfl
  obtain ⟨n,hn,r,ht⟩:=CoeffTerm.coefficient_term_all w q.coeff a q.readValue hc hv ha q.pre q.tail
  have hrel : Related coreLayout Phase.term (fun _=>.restart .drop)
      (CoeffTerm.input w q.coeff a q.pre (bits w q.readValue) q.tail)
      ⟨some (.term (.read .seek)),none,s⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [core_project]
    change CoeffLoad.coreOwners row (bits w a) (RowLookup.tokens q.pre.length)
      (RowLookup.tokens w) (bits w q.coeff).reverse k=_
    rw [hrow,prepared_owners]
  obtain ⟨u,hu,hview,hframe⟩:=halt_to_next coreLayout Phase.term (fun _=>.restart .drop)
    CoeffTerm.machine machine (fun _=>rfl) ht hrel
  have hu' : u=owners (CoeffTerm.afterTerm w q.coeff a q.readValue q.pre q.tail) (encodedStream w qs) := by
    funext k
    cases k with
    | core b=>have he:=congrFun hview b;rw [core_project] at he;exact he
    | stream=>exact hframe _ (by intro k;change CoeffLoad.Bank.stream≠CoeffLoad.Bank.core k;intro h;cases h)
  rw [hu'] at hu
  have hrestart:=CoeffRestart.restart_afterTerm w q.coeff a q.readValue q.pre q.tail r
  have hrel' : Related coreLayout Phase.restart (fun _=>.load .next)
      ⟨some .drop,r,CoeffTerm.afterTerm w q.coeff a q.readValue q.pre q.tail⟩
      ⟨some (.restart .drop),r,u⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [core_project,hu']
    rfl
  obtain ⟨z,hz,hview',hframe'⟩:=halt_to_next coreLayout Phase.restart (fun _=>.load .next)
    CoeffRestart.machine machine (fun _=>rfl) hrestart hrel'
  have he : z=(input w (q.coeff*q.readValue+a) row qs).stk := by
    funext k
    cases k with
    | core b=>
      have hh:=congrFun hview' b
      rw [core_project] at hh
      change z (.core b)=CoeffRestart.owners (q.pre++bits w q.readValue++q.tail) [] [] []
        (bits w (q.coeff*q.readValue+a)) b at hh
      rw [restart_owners,←hrow] at hh
      exact hh
    | stream=>
      rw [hframe' _ (by intro k;change CoeffLoad.Bank.stream≠CoeffLoad.Bank.core k;intro h;cases h),hu']
      rfl
  rw [he,hu'] at hz
  have hfull:=ticks_join (ticks_join (ticks_join hload (ticks_one hreset)) hu) hz
  refine ⟨_,?_,hfull⟩
  have hpre : q.pre.length≤row.length := by rw [hrow];simp
  omega

theorem finish (w a : ℕ) (row : List Bool) :
    Ticks (TM2.step machine) 3 (input w a row []) (output row w a) := by
  -- Three literal control transitions, no row movement.
  apply Ticks.cons (b:=⟨some (.load .done),some false,(output row w a).stk⟩)
  · simp [TM2.step,TM2.stepAux,machine,relocate,CoeffLoad.machine,CoeffLoad.pull,loadLayout,input,output,owners,encodedStream,Function.Embedding.coe_refl]
    funext b
    cases b <;> rfl
  apply Ticks.cons (b:=⟨some .done,some false,(output row w a).stk⟩)
  · rfl
  exact ticks_one rfl

theorem full_prepared_loop (w a : ℕ) (row : List Bool) (qs : List TermSpec)
    (hq : ∀ q∈qs,q.Valid w row) (h : a+termSum qs<2^w) :
    ∃ n≤qs.length*(3*row.length+20*w^2+35*w+27)+3,
      Ticks (TM2.step machine) n (input w a row qs) (output row w (a+termSum qs)) := by
  induction qs generalizing a with
  | nil=>exact ⟨3,by simp,by simpa [termSum] using finish w a row⟩
  | cons q qs ih=>
    have hsum : termSum (q::qs)=q.coeff*q.readValue+termSum qs := rfl
    rw [hsum] at h
    obtain ⟨n,hn,ht⟩:=one_term w a row q qs (hq q (by simp)) (by omega)
    obtain ⟨m,hm,hs⟩:=ih (q.coeff*q.readValue+a) (fun q hq'=>hq q (by simp [hq'])) (by omega)
    refine ⟨n+m,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,one_mul]
      omega
    · rw [hsum,show a+(q.coeff*q.readValue+termSum qs)=q.coeff*q.readValue+a+termSum qs by omega]
      exact ticks_join ht hs

end SharpSparseBases.Algorithm.Binary.CoeffLoop
