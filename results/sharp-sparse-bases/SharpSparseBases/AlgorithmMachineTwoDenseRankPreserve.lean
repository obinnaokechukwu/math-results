module
public import SharpSparseBases.AlgorithmMachineTwoDenseRankSource

/-! Actual preserving original dense mark-source conversion. A
charged copy supplies the destructive rank parser; the original
dense mark owner is not reset or consumed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDenseRankPreserve
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
inductive Bank | child (j:TwoDenseRankTable.Bank) | marks | work deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | copy (p:CompactCopy.Phase) | parse (p:TwoDenseRankTable.Phase) | done deriving DecidableEq,Fintype
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def copySlot:CompactCopy.Bank→Bank
  | .source=>.marks | .work=>.work | .out=>.child (.row (.rank .source))
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def parseLayout:Layout TwoDenseRankTable.Alphabet Alphabet:=⟨⟨Bank.child,fun _ _ h=>Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.parse .next) (CompactCopy.machine p)
  | .parse p=>relocate parseLayout Phase.parse (fun _=>.done) (TwoDenseRankTable.machine p)
  | .done=>.halt
def owners (s:TwoDenseRankTable.Bank→List Bool) (marks:List Bool):Bank→List Bool
  | .child j=>s j | .marks=>marks | .work=>[]
def parked (N R r:ℕ):TwoDenseRankTable.Bank→List Bool:=
  TwoDenseRankTable.owners [] [] [] (TwoDenseRankTable.tok N) (TwoDenseRankTable.tok R) (TwoDenseRankTable.tok r) [] [] []
variable {N R r:ℕ}
def input (T:TwoTable R r N):Cfg:=
  ⟨some (.copy .take),none,owners (parked N R r) (DenseRowRead.markedDense (available T) (marks T))⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | parse p=>rw [machine,relocate_calls];exact TwoDenseRankTable.stack_calls p
  | done=>decide
theorem copy_run (N R r:ℕ) (M:List Bool):
    Ticks (TM2.step machine) (2*M.length+3)
      ⟨some (.copy .take),none,owners (parked N R r) M⟩
      ⟨some (.parse .next),none,owners
        (TwoDenseRankTable.owners M [] [] (TwoDenseRankTable.tok N) (TwoDenseRankTable.tok R) (TwoDenseRankTable.tok r) [] [] []) M⟩:=by
  have h:=CompactCopy.encoded_copy M [] none
  simp only [List.append_nil] at h
  have hr:Related copyLayout Phase.copy (fun _=>.parse .next) (CompactCopy.cfg .take none M [] [])
    ⟨some (.copy .take),none,owners (parked N R r) M⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];cases j <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.parse .next)
    CompactCopy.machine machine (fun _=>rfl) h hr
  have hg (j:CompactCopy.Bank):u (copySlot j)=CompactCopy.owners M [] M j:=by
    have e:=congrFun hp j;change (u (copySlot j)).map id=_ at e;rw [List.map_id] at e;exact e
  have he:u=owners (TwoDenseRankTable.owners M [] [] (TwoDenseRankTable.tok N) (TwoDenseRankTable.tok R) (TwoDenseRankTable.tok r) [] [] []) M:=by
    funext j;cases j with
    | marks=>exact hg .source
    | work=>exact hg .work
    | child j=>cases j with
      | row j=>cases j with
        | rank j=>cases j with
          | source=>exact hg .out
          | _=>exact hf _ (by intro k e;cases k <;> cases e)
        | _=>exact hf _ (by intro k e;cases k <;> cases e)
      | _=>exact hf _ (by intro k e;cases k <;> cases e)
  subst u;exact hu
theorem encoded_source (T:TwoTable R r N):
    let M:=DenseRowRead.markedDense (available T) (marks T)
    ∃ u,Ticks (TM2.step machine) (2*M.length+3+TwoDenseRankTable.price N r (TwoDenseRankTable.ranks T)+1)
      (input T) ⟨none,none,u⟩ ∧
      u .marks=M ∧ u (.child .table)=TwoTableRead.tableWire (TwoTableRead.sourceRows T):=by
  intro M
  have h1:=copy_run N R r M
  have h2:=TwoDenseRankTable.encoded_source T
  have hr:Related parseLayout Phase.parse (fun _=>.done) (TwoDenseRankTable.cfg .next M [] [] (TwoDenseRankTable.tok N) (TwoDenseRankTable.tok R) (TwoDenseRankTable.tok r) [] [] [])
    ⟨some (.parse .next),none,owners
        (TwoDenseRankTable.owners M [] [] (TwoDenseRankTable.tok N) (TwoDenseRankTable.tok R) (TwoDenseRankTable.tok r) [] [] []) M⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next parseLayout Phase.parse (fun _=>.done) TwoDenseRankTable.machine machine (fun _=>rfl) h2 hr
  have h3:TM2.step machine ⟨some .done,none,u⟩=some ⟨none,none,u⟩:=rfl
  refine ⟨u,ticks_join (ticks_join h1 hu) (ticks_one h3),?_,?_⟩
  · exact hf .marks (by intro j e;cases e)
  · have e:=congrFun hp TwoDenseRankTable.Bank.table
    change (u (.child .table)).map id=_ at e
    rw [List.map_id] at e
    exact e
end SharpSparseBases.Algorithm.Binary.TwoDenseRankPreserve
