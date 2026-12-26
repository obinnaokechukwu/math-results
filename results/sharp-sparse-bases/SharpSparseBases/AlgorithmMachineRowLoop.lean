module
public import SharpSparseBases.AlgorithmMachineRowBridge

/-! # Actual repeated prepared coefficient evaluations produce whole row.
Each entry carries a stream of prepared terms. A single finite controller
physically initializes zero, runs the exact suffix-preserving coefficient
loop, emits the actual accumulator, and finally reverses the new row.
The old row and zero template remain in their original owners. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RowLoop
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open StackLinker CountedStackCompiler
abbrev Bank := RowBridge.Bank
abbrev Alphabet := RowBridge.Alphabet
abbrev Register := Option Bool
inductive Phase | bridge (p : RowBridge.Phase) | reset | compute (p : CoeffLoop.Phase) | done
deriving DecidableEq, Repr
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def bridgeLayout : Layout RowBridge.Alphabet Alphabet :=
  ⟨Function.Embedding.refl _,fun _=>Equiv.refl Bool⟩
def coreLayout : Layout CoeffLoop.Alphabet Alphabet :=
  ⟨⟨RowBridge.Bank.core,fun _ _ h=>RowBridge.Bank.core.inj h⟩,fun _=>Equiv.refl Bool⟩

def bridgeFinish (r : Register) : Phase :=
  match r with
  | some true=>.reset
  | some false=>.done
  | none=>.bridge .scan

def machine : Phase→Stmt
  | .bridge p=>relocate bridgeLayout Phase.bridge bridgeFinish (RowBridge.machine p)
  | .reset=>.load (fun _=>none) (.goto fun _=>.compute (.load .next))
  | .compute p=>relocate coreLayout Phase.compute (fun _=>.bridge .emit) (CoeffLoop.machine p)
  | .done=>.halt

def owners (core : ∀ b,List (CoeffLoop.Alphabet b)) (zero temp rev out : List Bool) :
    ∀ b : Bank,List (Alphabet b)
  | .core b=>core b | .zero=>zero | .temp=>temp | .reverseRow=>rev | .output=>out

def encodedRowStream (w : ℕ) : List (List CoeffLoop.TermSpec)→List Bool
  | []=>[false]
  | qs::rest=>true::(CoeffLoop.encodedStream w qs++encodedRowStream w rest)

def zeroWord (w : ℕ) := List.replicate w false
theorem bits_zero (w : ℕ) : bits w 0=zeroWord w := by
  induction w with
  | zero=>rfl
  | succ w ih=>simp [bits,zeroWord,List.replicate_succ] at *
               rw [ih]
theorem zeroWord_reverse (w : ℕ) : (zeroWord w).reverse=bits w 0 := by
  rw [bits_zero]
  simp [zeroWord]

def input (w : ℕ) (row rev : List Bool) (entries : List (List CoeffLoop.TermSpec)) : Cfg :=
  ⟨some (.bridge .scan),none,
    RowBridge.owners row [] (encodedRowStream w entries) (zeroWord w) [] rev []⟩

def output (w : ℕ) (row newRow : List Bool) : Cfg :=
  ⟨none,some false,RowBridge.owners row [] [] (zeroWord w) [] [] newRow⟩

def resultRow (w : ℕ) (entries : List (List CoeffLoop.TermSpec)) : List Bool :=
  entries.flatMap fun qs=>bits w (CoeffLoop.termSum qs)

def price (w L : ℕ) (entries : List (List CoeffLoop.TermSpec)) : ℕ :=
  (entries.map fun qs=>qs.length*(3*L+20*w^2+35*w+27)+4*w+10).sum+3

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | bridge p=>rw [machine,relocate_calls]; exact (RowBridge.stack_calls p).trans (by decide)
  | compute p=>rw [machine,relocate_calls];exact CoeffLoop.stack_calls p
  | reset=>decide
  | done=>decide

private theorem bridge_project (s : ∀ k,List (Alphabet k)) : project bridgeLayout s=s := by
  funext k
  change (s k).map id=_
  simp

private theorem core_project (s : ∀ k,List (Alphabet k)) (b : CoeffLoop.Bank) :
    project coreLayout s b=s (.core b) := by
  change (s (.core b)).map id=_
  simp

theorem one_entry (w : ℕ) (row rev : List Bool) (qs : List CoeffLoop.TermSpec)
    (rest : List (List CoeffLoop.TermSpec)) (hq : ∀ q∈qs,q.Valid w row)
    (h : CoeffLoop.termSum qs<2^w) :
    ∃ n≤qs.length*(3*row.length+20*w^2+35*w+27)+3*w+10,
      Ticks (TM2.step machine) n (input w row rev (qs::rest))
        (input w row ((bits w (CoeffLoop.termSum qs)).reverse++rev) rest) := by
  let stream:=CoeffLoop.encodedStream w qs++encodedRowStream w rest
  have hprep:=RowBridge.prepare_entry row stream (zeroWord w) rev [] none
  have hr : Related bridgeLayout Phase.bridge bridgeFinish
      (RowBridge.cfg (some .scan) none row [] (true::stream) (zeroWord w) [] rev [])
      (input w row rev (qs::rest)) := by
    refine ⟨rfl,rfl,?_⟩
    rw [bridge_project]
    rfl
  obtain ⟨s,hs,hview,_⟩:=halt_to_next bridgeLayout Phase.bridge bridgeFinish
    RowBridge.machine machine (fun _=>rfl) hprep hr
  rw [bridge_project] at hview
  have he : s=RowBridge.owners row (bits w 0) stream (zeroWord w) [] rev [] := by
    rw [hview,zeroWord_reverse]
  rw [he] at hs
  let owner:=RowBridge.owners row (bits w 0) stream (zeroWord w) [] rev []
  have hreset : TM2.step machine ⟨some .reset,some true,owner⟩=
      some ⟨some (.compute (.load .next)),none,owner⟩ := rfl
  obtain ⟨n,hn,ht⟩:=CoeffLoop.full_prepared_loop_tail w 0 row qs (encodedRowStream w rest) hq (by simpa using h)
  have hr' : Related coreLayout Phase.compute (fun _=>.bridge .emit)
      (CoeffLoop.inputTail w 0 row qs (encodedRowStream w rest))
      ⟨some (.compute (.load .next)),none,owner⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    rw [core_project]
    rfl
  obtain ⟨u,hu,hout,hframe⟩:=halt_to_next coreLayout Phase.compute (fun _=>.bridge .emit)
    CoeffLoop.machine machine (fun _=>rfl) ht hr'
  have hu' : u=RowBridge.owners row (bits w (CoeffLoop.termSum qs)) (encodedRowStream w rest)
      (zeroWord w) [] rev [] := by
    funext b
    cases b with
    | core k=>
      have hh:=congrFun hout k
      rw [core_project] at hh
      simpa [CoeffLoop.outputTail,RowBridge.owners,CoeffLoop.owners] using hh
    | zero=>exact hframe _ (by intro k;change RowBridge.Bank.zero≠RowBridge.Bank.core k;intro h;cases h)
    | temp=>exact hframe _ (by intro k;change RowBridge.Bank.temp≠RowBridge.Bank.core k;intro h;cases h)
    | reverseRow=>exact hframe _ (by intro k;change RowBridge.Bank.reverseRow≠RowBridge.Bank.core k;intro h;cases h)
    | output=>exact hframe _ (by intro k;change RowBridge.Bank.output≠RowBridge.Bank.core k;intro h;cases h)
  rw [hu'] at hu
  have hemit:=RowBridge.emit_entry row (bits w (CoeffLoop.termSum qs)) (encodedRowStream w rest)
    (zeroWord w) rev [] (some false)
  have hre : Related bridgeLayout Phase.bridge bridgeFinish
      (RowBridge.cfg (some .emit) (some false) row (bits w (CoeffLoop.termSum qs))
        (encodedRowStream w rest) (zeroWord w) [] rev [])
      ⟨some (.bridge .emit),some false,u⟩ := by
    refine ⟨rfl,rfl,?_⟩
    rw [bridge_project,hu']
    rfl
  obtain ⟨z,hz,hv,_⟩:=halt_to_next bridgeLayout Phase.bridge bridgeFinish
    RowBridge.machine machine (fun _=>rfl) hemit hre
  rw [bridge_project] at hv
  rw [hv,hu'] at hz
  have hfull:=ticks_join (ticks_join (ticks_join hs (ticks_one hreset)) hu) hz
  refine ⟨2*(zeroWord w).length+4+1+n+((bits w (CoeffLoop.termSum qs)).length+2),?_,?_⟩
  · simp [zeroWord,bits_length]
    omega
  · exact hfull

theorem finish (w : ℕ) (row rev : List Bool) :
    Ticks (TM2.step machine) (rev.length+4) (input w row rev []) (output w row rev.reverse) := by
  have h:=RowBridge.finish_row row [] (zeroWord w) rev none
  have hr : Related bridgeLayout Phase.bridge bridgeFinish
      (RowBridge.cfg (some .scan) none row [] [false] (zeroWord w) [] rev []) (input w row rev []) := by
    refine ⟨rfl,rfl,?_⟩
    rw [bridge_project]
    rfl
  obtain ⟨s,hs,hview,_⟩:=halt_to_next bridgeLayout Phase.bridge bridgeFinish
    RowBridge.machine machine (fun _=>rfl) h hr
  rw [bridge_project] at hview
  rw [hview] at hs
  have hh : TM2.step machine ⟨some .done,some false,(output w row rev.reverse).stk⟩=
      some (output w row rev.reverse) := rfl
  rw [show rev.length+4=rev.length+3+1 by omega]
  exact ticks_join hs (ticks_one hh)

theorem full_row (w : ℕ) (row rev : List Bool) (entries : List (List CoeffLoop.TermSpec))
    (hq : ∀ qs∈entries,∀ q∈qs,q.Valid w row)
    (hf : ∀ qs∈entries,CoeffLoop.termSum qs<2^w) :
    ∃ n≤price w row.length entries+rev.length+1,
      Ticks (TM2.step machine) n (input w row rev entries)
        (output w row (rev.reverse++resultRow w entries)) := by
  induction entries generalizing rev with
  | nil=>exact ⟨rev.length+4,by simp [price];omega,by simpa [resultRow] using finish w row rev⟩
  | cons qs rest ih=>
    obtain ⟨n,hn,ht⟩:=one_entry w row rev qs rest (hq qs (by simp)) (hf qs (by simp))
    obtain ⟨m,hm,hs⟩:=ih ((bits w (CoeffLoop.termSum qs)).reverse++rev)
      (fun qs hq'=>hq qs (by simp [hq'])) (fun qs hq'=>hf qs (by simp [hq']))
    refine ⟨n+m,?_,?_⟩
    · simp [price,bits_length] at hm ⊢
      omega
    · simpa [resultRow,List.reverse_append,List.reverse_reverse,List.append_assoc] using ticks_join ht hs

end SharpSparseBases.Algorithm.Binary.RowLoop
