module
public import SharpSparseBases.AlgorithmMachineTwoDirectScratchSeedData
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRankFront
open TwoSampleRowSource TwoDirectFeedback
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
local instance rbEq:DecidableEq RB:=TwoDirectRankFront.rEq
local instance childEq:DecidableEq TwoAllTrials.Child:=TwoDirectRankFront.cEq
local instance retireEq:DecidableEq TwoTrialRetire.Bank:=TwoDirectRankFront.rrEq
local instance allEq:DecidableEq TwoAllTrials.Bank:=TwoDirectRankFront.aEq
local instance tbEq:DecidableEq TB:=TwoDirectRankFront.tEq
local instance rankEq:DecidableEq Bank:=TwoDirectRankFront.bEq
local instance candEq:DecidableEq TwoResidualCandidates.B:=TwoDirectAllQueue.bankEq
local instance hostEq:DecidableEq TwoDirectRoundHost.Bank:=TwoDirectRoundHost.bankEq
def residualRankSlot (j:Bank):TwoResidualCandidates.B:=.inl (.inl (.inl j))
def hostRankSlot (j:Bank):TwoDirectRoundHost.Bank:=.inr (.inl (.inr (residualRankSlot j)))
def baseBank (j:TwoFrameLibrary.Base):Bank:=.inr (.inl (libBank j))
def widthBank (i:Fin TwoWidthCircuit.S):Bank:=
  .inr (.inl (.inr (.inl (TwoAllTrials.childSlot (.inl (.source i))))))
def enumBank (f:TwoThresholdTriples.Field):Bank:=.inr (.inl (.inl (.value f)))
def streamBank:Bank:=.inr (.inl (.inr (.inl TwoAllTrials.streamOwner)))
def fixedList:List Bank:=[widthBank 1,widthBank 2,widthBank 3,enumBank .l,enumBank .k,enumBank .t,streamBank,baseBank .tail]
def variesList:List Bank:=[baseBank (.dense true),baseBank (.dense false),baseBank .zeroN,baseBank .zeroR,baseBank .zeroC]
theorem base_rank_slot (j:TwoFrameLibrary.Base):residualRankSlot (baseBank j)=TwoResidualCandidates.lib j:=rfl
theorem route_nonvar {j:Bank} (h:(TwoResidualCandidates.route (residualRankSlot j)).isSome=false):j∉variesList:=by
  intro hj
  simp only [variesList,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl
  · have hh:(TwoResidualCandidates.route (TwoResidualCandidates.lib (.dense true))).isSome=true:=by simp [TwoResidualCandidates.route,TwoResidualCandidates.lib,TwoDirectSampleFixed.lib,libBank,TwoAllTrials.childSlot,TwoLibraryOps.base]
    rw [base_rank_slot,hh] at h;contradiction
  · have hh:(TwoResidualCandidates.route (TwoResidualCandidates.lib (.dense false))).isSome=true:=by simp [TwoResidualCandidates.route,TwoResidualCandidates.lib,TwoDirectSampleFixed.lib,libBank,TwoAllTrials.childSlot,TwoLibraryOps.base]
    rw [base_rank_slot,hh] at h;contradiction
  · have hh:(TwoResidualCandidates.route (TwoResidualCandidates.lib .zeroN)).isSome=true:=by simp [TwoResidualCandidates.route,TwoResidualCandidates.lib,TwoDirectSampleFixed.lib,libBank,TwoAllTrials.childSlot,TwoLibraryOps.base]
    rw [base_rank_slot,hh] at h;contradiction
  · have hh:(TwoResidualCandidates.route (TwoResidualCandidates.lib .zeroR)).isSome=true:=by simp [TwoResidualCandidates.route,TwoResidualCandidates.lib,TwoDirectSampleFixed.lib,libBank,TwoAllTrials.childSlot,TwoLibraryOps.base]
    rw [base_rank_slot,hh] at h;contradiction
  · have hh:(TwoResidualCandidates.route (TwoResidualCandidates.lib .zeroC)).isSome=true:=by simp [TwoResidualCandidates.route,TwoResidualCandidates.lib,TwoDirectSampleFixed.lib,libBank,TwoAllTrials.childSlot,TwoLibraryOps.base]
    rw [base_rank_slot,hh] at h;contradiction
theorem fixed_host_slot (j:Bank) (hj:j∈fixedList):∃i:Fin 11,hostRankSlot j=TwoDirectScratchSeed.slots i:=by
  simp only [fixedList,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨7,rfl⟩
  · exact ⟨8,rfl⟩
  · exact ⟨9,rfl⟩

theorem rank_nonzero_class {N a:ℕ} (T:TwoTable N a N) (j:Bank)
    (hj:j∉variesList) (hf:j∉fixedList):
    (initial T).stk j=[]:=by
  cases j with
  | inl j=>change (if (routeAlias j).isSome then [] else [])=[];split <;> rfl
  | inr j=>cases j with
    | inr j=>rfl
    | inl j=>
      change blankDirect T j=[]
      by_cases htab:j=libBank .table
      · subst j;exact Function.update_self _ _ _
      · unfold blankDirect
        rw [Function.update_of_ne htab]
        cases j with
        | inl j=>
          cases j <;> try rfl
          rename_i f
          cases f <;> exact (hf (by simp [fixedList,enumBank])).elim
        | inr j=>cases j with
          | inr j=>rfl
          | inl j=>cases j with
            | inr b=>cases b with
              | false=>exact (hf (by simp [fixedList,streamBank,TwoAllTrials.streamOwner])).elim
              | true=>rfl
            | inl j=>cases j with
              | inr j=>rfl
              | inl j=>
                change (TwoRawWidthAlias.rawInput T 0 0 0 [false]).stk j=[]
                cases j with
                | inl j=>
                  change TwoRawWidthAlias.parkedWidth (TwoWidthCircuit.input N 0 N a).stk j=[]
                  cases j with
                  | child j=>rfl
                  | work=>rfl
                  | source i=>
                    fin_cases i
                    · rfl
                    · exact (hf (show widthBank 1∈fixedList from by simp [fixedList])).elim
                    · exact (hf (show widthBank 2∈fixedList from by simp [fixedList])).elim
                    · exact (hf (show widthBank 3∈fixedList from by simp [fixedList])).elim
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                | inr j=>cases j with
                  | inr j=>cases j <;> rfl
                  | inl j=>
                    change TwoRawWidthAlias.rawLib N N a 0 0 0
                      (TwoTableRead.tableWire (TwoTableRead.sourceRows T))
                      (DenseRowRead.dense (available T)) (DenseRowRead.markedDense (available T) (marks T)) [false] j=[]
                    cases j with
                    | work j=>rfl
                    | data j=>cases j with
                      | inr j=>cases j <;> rfl
                      | inl j=>
                        cases j with
                        | dense side=>cases side <;> exact (hj (by simp [variesList,baseBank,libBank,TwoAllTrials.childSlot,TwoLibraryOps.base])).elim
                        | zeroN | zeroR | zeroC=>exact (hj (by simp [variesList,baseBank,libBank,TwoAllTrials.childSlot,TwoLibraryOps.base])).elim
                        | tail=>exact (hf (by simp [fixedList,baseBank,libBank,TwoAllTrials.childSlot,TwoLibraryOps.base])).elim
                        | table=>exact (htab rfl).elim
                        | future q=>cases q <;> rfl
                        | cap i j | query i j=>cases i <;> cases j <;> rfl
                        | _=>rfl
theorem rank_blank {N a:ℕ} (T:TwoTable N a N) (j:Bank)
    (h:(TwoResidualCandidates.route (residualRankSlot j)).isSome=false)
    (hOther:∀i:Fin 11,hostRankSlot j≠TwoDirectScratchSeed.slots i):
    (initial T).stk j=[]:=by
  apply rank_nonzero_class T j (route_nonvar h)
  intro hf
  obtain ⟨i,he⟩:=fixed_host_slot j hf
  exact hOther i he
end SharpSparseBases.Algorithm.Binary.TwoDirectRankFront
