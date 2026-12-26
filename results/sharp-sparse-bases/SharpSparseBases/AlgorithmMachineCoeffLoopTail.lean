module
public import SharpSparseBases.AlgorithmMachineCoeffLoop

/-! # Suffix-preserving complete prepared coefficient loop.
The child terminator is physically consumed; an arbitrary following
stream suffix remains owned unchanged, enabling actual row-level
composition without free resetting or duplicating the stream. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CoeffLoop
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open StackLinker

def inputTail (w a : ℕ) (row : List Bool) (qs : List TermSpec) (tail : List Bool) : Cfg :=
  ⟨some (.load .next),none,owners
    (CoeffLoad.coreOwners row (bits w a) [] [] []) (encodedStream w qs++tail)⟩

def outputTail (row : List Bool) (w a : ℕ) (tail : List Bool) : Cfg :=
  ⟨none,some false,owners (CoeffLoad.coreOwners row (bits w a) [] [] []) tail⟩

private theorem load_project (s : ∀ k,List (Alphabet k)) : project loadLayout s=s := by
  funext k
  change (s k).map id=_
  simp

private theorem core_project (s : ∀ k,List (Alphabet k)) (b : CoeffTerm.Bank) :
    project coreLayout s b=s (.core b) := by
  change (s (.core b)).map id=_
  simp

private theorem load_stage_tail (w a : ℕ) (row : List Bool) (q : TermSpec) (qs : List TermSpec) (tail : List Bool) :
    Ticks (TM2.step machine) (q.pre.length+3*w+5) (inputTail w a row (q::qs) tail)
      ⟨some .reset,some true,owners (CoeffLoad.coreOwners row (bits w a)
        (RowLookup.tokens q.pre.length) (RowLookup.tokens w) (bits w q.coeff).reverse)
        (encodedStream w qs++tail)⟩ := by
  have h:=CoeffLoad.load_packet q.pre.length w (bits w q.coeff) row (bits w a) (encodedStream w qs++tail) none
  have hrel : Related loadLayout Phase.load loadFinish
      (CoeffLoad.cfg (some .next) none row (bits w a) [] [] [] ((CoeffLoad.packet q.pre.length w (bits w q.coeff))++(encodedStream w qs++tail)))
      (inputTail w a row (q::qs) tail) := by
    refine ⟨rfl,rfl,?_⟩
    rw [load_project]
    simp [inputTail,encodedStream,CoeffLoad.cfg,List.append_assoc]
    funext k
    cases k <;> rfl
  obtain ⟨s,hs,hview,_⟩:=halt_to_next loadLayout Phase.load loadFinish
    CoeffLoad.machine machine (fun _=>rfl) h hrel
  rw [load_project] at hview
  rw [hview] at hs
  rw [show q.pre.length+3*w+5=q.pre.length+w+2*w+5 by omega]
  have he : CoeffLoad.owners row (bits w a) (RowLookup.tokens q.pre.length)
      (RowLookup.tokens w) (bits w q.coeff).reverse (encodedStream w qs++tail) =
      owners (CoeffLoad.coreOwners row (bits w a) (RowLookup.tokens q.pre.length)
        (RowLookup.tokens w) (bits w q.coeff).reverse) (encodedStream w qs++tail) := by
    funext k
    cases k <;> rfl
  simpa [loadFinish,CoeffLoad.cfg,bits_length,he,List.append_assoc] using hs

theorem one_term_tail (w a : ℕ) (row : List Bool) (q : TermSpec) (qs : List TermSpec) (tail : List Bool)
    (hq : q.Valid w row) (ha : q.coeff*q.readValue+a<2^w) :
    ∃ n≤3*row.length+20*w^2+35*w+27,
      Ticks (TM2.step machine) n (inputTail w a row (q::qs) tail)
        (inputTail w (q.coeff*q.readValue+a) row qs tail) := by
  obtain ⟨hrow,hc,hv⟩:=hq
  let s:=owners (CoeffLoad.coreOwners row (bits w a) (RowLookup.tokens q.pre.length)
    (RowLookup.tokens w) (bits w q.coeff).reverse) (encodedStream w qs++tail)
  have hload:=load_stage_tail w a row q qs tail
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
  have hu' : u=owners (CoeffTerm.afterTerm w q.coeff a q.readValue q.pre q.tail) (encodedStream w qs++tail) := by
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
  have he : z=(inputTail w (q.coeff*q.readValue+a) row qs tail).stk := by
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

theorem finish_tail (w a : ℕ) (row tail : List Bool) :
    Ticks (TM2.step machine) 3 (inputTail w a row [] tail) (outputTail row w a tail) := by
  -- Three literal control transitions, no row movement.
  apply Ticks.cons (b:=⟨some (.load .done),some false,(outputTail row w a tail).stk⟩)
  · simp [TM2.step,TM2.stepAux,machine,relocate,CoeffLoad.machine,CoeffLoad.pull,loadLayout,inputTail,outputTail,owners,encodedStream,Function.Embedding.coe_refl]
    funext b
    cases b <;> rfl
  apply Ticks.cons (b:=⟨some .done,some false,(outputTail row w a tail).stk⟩)
  · rfl
  exact ticks_one rfl

theorem full_prepared_loop_tail (w a : ℕ) (row : List Bool) (qs : List TermSpec) (tail : List Bool)
    (hq : ∀ q∈qs,q.Valid w row) (h : a+termSum qs<2^w) :
    ∃ n≤qs.length*(3*row.length+20*w^2+35*w+27)+3,
      Ticks (TM2.step machine) n (inputTail w a row qs tail) (outputTail row w (a+termSum qs) tail) := by
  induction qs generalizing a with
  | nil=>exact ⟨3,by simp,by simpa [termSum] using finish_tail w a row tail⟩
  | cons q qs ih=>
    have hsum : termSum (q::qs)=q.coeff*q.readValue+termSum qs := rfl
    rw [hsum] at h
    obtain ⟨n,hn,ht⟩:=one_term_tail w a row q qs tail (hq q (by simp)) (by omega)
    obtain ⟨m,hm,hs⟩:=ih (q.coeff*q.readValue+a) (fun q hq'=>hq q (by simp [hq'])) (by omega)
    refine ⟨n+m,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,one_mul]
      omega
    · rw [hsum,show a+(q.coeff*q.readValue+termSum qs)=q.coeff*q.readValue+a+termSum qs by omega]
      exact ticks_join ht hs


end SharpSparseBases.Algorithm.Binary.CoeffLoop
