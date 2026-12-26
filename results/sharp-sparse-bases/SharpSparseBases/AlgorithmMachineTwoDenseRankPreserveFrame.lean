module
public import SharpSparseBases.AlgorithmMachineTwoDenseRankTape

/-! Stronger complete physical endpoint of the already verified
source-rank recovery. In addition to original marks and computed
table, the actual N and r count owners survive unchanged. All other
scratch is exactly as shown, so source aliases can be used directly. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDenseRankPreserve
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
variable {N R r:ℕ}
def finalWords (T:TwoTable R r N):Bank→List Bool:=
  owners (TwoDenseRankTable.owners [] [] [] (TwoDenseRankTable.tok N) []
    (TwoDenseRankTable.tok r) [] [] (TwoTableRead.tableWire (TwoTableRead.sourceRows T)))
    (DenseRowRead.markedDense (available T) (marks T))
theorem encoded_frame (T:TwoTable R r N):
    let M:=DenseRowRead.markedDense (available T) (marks T)
    Ticks (TM2.step machine) (2*M.length+3+TwoDenseRankTable.price N r (TwoDenseRankTable.ranks T)+1)
      (input T) ⟨none,none,finalWords T⟩:=by
  intro M
  have h1:=copy_run N R r M
  have h2:=TwoDenseRankTable.encoded_source T
  have hr:Related parseLayout Phase.parse (fun _=>.done) (TwoDenseRankTable.cfg .next M [] [] (TwoDenseRankTable.tok N) (TwoDenseRankTable.tok R) (TwoDenseRankTable.tok r) [] [] [])
    ⟨some (.parse .next),none,owners
        (TwoDenseRankTable.owners M [] [] (TwoDenseRankTable.tok N) (TwoDenseRankTable.tok R) (TwoDenseRankTable.tok r) [] [] []) M⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next parseLayout Phase.parse (fun _=>.done) TwoDenseRankTable.machine machine (fun _=>rfl) h2 hr
  have he:u=finalWords T:=by
    funext j;cases j with
    | marks=>exact hf _ (by intro j e;cases e)
    | work=>exact hf _ (by intro j e;cases e)
    | child j=>have e:=congrFun hp j
               change (u (.child j)).map id=TwoDenseRankTable.owners [] [] [] (TwoDenseRankTable.tok N) [] (TwoDenseRankTable.tok r) [] [] (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) j at e
               rw [List.map_id] at e;exact e
  subst u
  exact ticks_join (ticks_join h1 hu) (ticks_one rfl)
end SharpSparseBases.Algorithm.Binary.TwoDenseRankPreserve
