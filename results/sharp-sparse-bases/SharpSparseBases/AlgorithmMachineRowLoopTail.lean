module
public import SharpSparseBases.AlgorithmMachineRowLoop

/-! # Suffix-preserving physical row evaluation.
The row terminator is consumed; the remaining factor stream is retained
in the same physical owner at the exact output boundary. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RowLoop
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open StackLinker CountedStackCompiler

def inputTail (w : ℕ) (row rev : List Bool) (entries : List (List CoeffLoop.TermSpec)) (tail : List Bool) : Cfg :=
  ⟨some (.bridge .scan),none,
    RowBridge.owners row [] (encodedRowStream w entries++tail) (zeroWord w) [] rev []⟩

def outputTail (w : ℕ) (row newRow tail : List Bool) : Cfg :=
  ⟨none,some false,RowBridge.owners row [] tail (zeroWord w) [] [] newRow⟩

private theorem bridge_project (s : ∀ k,List (Alphabet k)) : project bridgeLayout s=s := by
  funext k
  change (s k).map id=_
  simp

private theorem core_project (s : ∀ k,List (Alphabet k)) (b : CoeffLoop.Bank) :
    project coreLayout s b=s (.core b) := by
  change (s (.core b)).map id=_
  simp

theorem one_entry_tail (w : ℕ) (row rev : List Bool) (qs : List CoeffLoop.TermSpec)
    (rest : List (List CoeffLoop.TermSpec)) (tail : List Bool) (hq : ∀ q∈qs,q.Valid w row)
    (h : CoeffLoop.termSum qs<2^w) :
    ∃ n≤qs.length*(3*row.length+20*w^2+35*w+27)+3*w+10,
      Ticks (TM2.step machine) n (inputTail w row rev (qs::rest) tail)
        (inputTail w row ((bits w (CoeffLoop.termSum qs)).reverse++rev) rest tail) := by
  let stream:=CoeffLoop.encodedStream w qs++(encodedRowStream w rest++tail)
  have hprep:=RowBridge.prepare_entry row stream (zeroWord w) rev [] none
  have hr : Related bridgeLayout Phase.bridge bridgeFinish
      (RowBridge.cfg (some .scan) none row [] (true::stream) (zeroWord w) [] rev [])
      (inputTail w row rev (qs::rest) tail) := by
    refine ⟨rfl,rfl,?_⟩
    rw [bridge_project]
    simp [inputTail,encodedRowStream,stream,RowBridge.cfg,List.append_assoc]
  obtain ⟨s,hs,hview,_⟩:=halt_to_next bridgeLayout Phase.bridge bridgeFinish
    RowBridge.machine machine (fun _=>rfl) hprep hr
  rw [bridge_project] at hview
  have he : s=RowBridge.owners row (bits w 0) stream (zeroWord w) [] rev [] := by
    rw [hview,zeroWord_reverse]
  rw [he] at hs
  let owner:=RowBridge.owners row (bits w 0) stream (zeroWord w) [] rev []
  have hreset : TM2.step machine ⟨some .reset,some true,owner⟩=
      some ⟨some (.compute (.load .next)),none,owner⟩ := rfl
  obtain ⟨n,hn,ht⟩:=CoeffLoop.full_prepared_loop_tail w 0 row qs (encodedRowStream w rest++tail) hq (by simpa using h)
  have hr' : Related coreLayout Phase.compute (fun _=>.bridge .emit)
      (CoeffLoop.inputTail w 0 row qs (encodedRowStream w rest++tail))
      ⟨some (.compute (.load .next)),none,owner⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    rw [core_project]
    rfl
  obtain ⟨u,hu,hout,hframe⟩:=halt_to_next coreLayout Phase.compute (fun _=>.bridge .emit)
    CoeffLoop.machine machine (fun _=>rfl) ht hr'
  have hu' : u=RowBridge.owners row (bits w (CoeffLoop.termSum qs)) (encodedRowStream w rest++tail)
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
  have hemit:=RowBridge.emit_entry row (bits w (CoeffLoop.termSum qs)) (encodedRowStream w rest++tail)
    (zeroWord w) rev [] (some false)
  have hre : Related bridgeLayout Phase.bridge bridgeFinish
      (RowBridge.cfg (some .emit) (some false) row (bits w (CoeffLoop.termSum qs))
        (encodedRowStream w rest++tail) (zeroWord w) [] rev [])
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

theorem finish_tail (w : ℕ) (row rev tail : List Bool) :
    Ticks (TM2.step machine) (rev.length+4) (inputTail w row rev [] tail) (outputTail w row rev.reverse tail) := by
  have h:=RowBridge.finish_row row tail (zeroWord w) rev none
  have hr : Related bridgeLayout Phase.bridge bridgeFinish
      (RowBridge.cfg (some .scan) none row [] (false::tail) (zeroWord w) [] rev []) (inputTail w row rev [] tail) := by
    refine ⟨rfl,rfl,?_⟩
    rw [bridge_project]
    rfl
  obtain ⟨s,hs,hview,_⟩:=halt_to_next bridgeLayout Phase.bridge bridgeFinish
    RowBridge.machine machine (fun _=>rfl) h hr
  rw [bridge_project] at hview
  rw [hview] at hs
  have hh : TM2.step machine ⟨some .done,some false,(outputTail w row rev.reverse tail).stk⟩=
      some (outputTail w row rev.reverse tail) := rfl
  rw [show rev.length+4=rev.length+3+1 by omega]
  exact ticks_join hs (ticks_one hh)

theorem full_row_tail (w : ℕ) (row rev : List Bool) (entries : List (List CoeffLoop.TermSpec)) (tail : List Bool)
    (hq : ∀ qs∈entries,∀ q∈qs,q.Valid w row)
    (hf : ∀ qs∈entries,CoeffLoop.termSum qs<2^w) :
    ∃ n≤price w row.length entries+rev.length+1,
      Ticks (TM2.step machine) n (inputTail w row rev entries tail)
        (outputTail w row (rev.reverse++resultRow w entries) tail) := by
  induction entries generalizing rev with
  | nil=>exact ⟨rev.length+4,by simp [price];omega,by simpa [resultRow] using finish_tail w row rev tail⟩
  | cons qs rest ih=>
    obtain ⟨n,hn,ht⟩:=one_entry_tail w row rev qs rest tail (hq qs (by simp)) (hf qs (by simp))
    obtain ⟨m,hm,hs⟩:=ih ((bits w (CoeffLoop.termSum qs)).reverse++rev)
      (fun qs hq'=>hq qs (by simp [hq'])) (fun qs hq'=>hf qs (by simp [hq']))
    refine ⟨n+m,?_,?_⟩
    · simp [price,bits_length] at hm ⊢
      omega
    · simpa [resultRow,List.reverse_append,List.reverse_reverse,List.append_assoc] using ticks_join ht hs


end SharpSparseBases.Algorithm.Binary.RowLoop
