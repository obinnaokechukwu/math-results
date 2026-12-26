module
public import SharpSparseBases.AlgorithmMachineTwoFramePlanBranch
public import SharpSparseBases.AlgorithmMachineTwoInitializedPrefix

/-! Literal score and candidate static frame routing. Every initial
word is determined by source dimensions and the actual retained table;
candidate score numerator owners are empty before their paid copies. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFramePlanInitial
open TwoFramePlanBranch TwoCountJobs TwoScoreSource TwoTableLoopSource
set_option synthInstance.maxSize 10000
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
inductive Key
  | empty | zeroV | denomOne | zeroN | zeroB
  | branch (initial pair:Bool) (code:Code)
  deriving DecidableEq,Fintype

def denote (N R r B k:ℕ) (tab:List Bool):Key→List Bool
  | .empty=>[] | .zeroV=>bits (scaleWidth N B R r) 0
  | .denomOne=>MultiplierProduct.wire (scaleWidth N B R r) [1]
  | .zeroN=>List.replicate N false | .zeroB=>List.replicate B false
  | .branch initial pair c=>TwoFramePlanBranch.value N R r B (scaleWidth N B R r)
      (if initial then B else B-1) k 1 pair tab c

def rawPlan (j:RawScoreLoop.Bank):Key:=
  match j with
  | .inr (.inl _)=>.zeroV
  | .inl q=>if q=RawScoreLoop.denominatorBank then .denomOne else .empty
  | _=>.empty

def initialPlan:TwoTableInitial.Bank→Key
  | .inl (b,j)=>if !b && TwoTableBoth.shared false j then .empty else .branch true b (branchPlan b j)
  | .inr j=>if (TwoTableInitial.sideOf j).isSome then .empty else
      match j with | .inl (_,q)=>rawPlan q | _=>.empty

variable {N R r:ℕ} {Z:Fin 0→Type}
theorem raw_exact (N R r B k:ℕ) (tab:List Bool) (j:RawScoreLoop.Bank) (h:j≠RawScoreLoop.stream):
    (RawScoreLoop.input (scaleWidth N B R r) 0 0 [1] []).stk j=
      denote N R r B k tab (rawPlan j):=by
  cases j with
  | inl j=>by_cases e:j=RawScoreLoop.denominatorBank <;> simp [rawPlan,e,denote,RawScoreLoop.input,RawScoreLoop.cfg,RawScoreLoop.owners]
  | inr j=>cases j with
    | inl b=>cases b <;> rfl
    | inr b=>
      cases b
      · exact (h rfl).elim
      · rfl

theorem initial_exact (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r) (j:TwoTableInitial.Bank):
    (TwoTableInitial.input T k B hR hr).stk j=
      denote N R r B k (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) (initialPlan j):=by
  cases j with
  | inl q=>
    rcases q with ⟨b,j⟩
    cases b
    · change (if TwoTableBoth.shared false j then [] else TwoTableBoth.branchIn false B (scaleWidth N B R r) B k 1 T emptyPrefix hR hr [false] j)=_
      by_cases e:TwoTableBoth.shared false j
      · simp [initialPlan,e,denote]
      · simp only [initialPlan,Bool.not_false,Bool.true_and,e,ite_false,denote,ite_true]
        exact branch_exact false B _ B k 1 T hR hr j
    · exact branch_exact true B _ B k 1 T hR hr j
  | inr j=>
    cases e:TwoTableInitial.sideOf j with
    | some b=>simp [TwoTableInitial.input,TwoTableInitial.owners,TwoTableInitial.ready,e,initialPlan,denote]
    | none=>
      have hh:=TwoTableInitial.ready_exact (scaleWidth N B R r) [] [] j e
      change TwoTableInitial.ready _ j=_
      rw [hh]
      simp only [initialPlan,e,Option.isSome_none,Bool.false_eq_true,ite_false]
      cases j with
      | inl q=>
        rcases q with ⟨b,j⟩
        have h:j≠RawScoreLoop.stream:=by
          intro hj;subst j;cases b <;> cases e
        cases b <;> exact raw_exact N R r B k _ j h
      | inr q=>cases q <;> rfl

def candidatePlan:TwoTableCandidate.Bank→Key
  | .gen (b,j)=>if (b,j)=TwoTableCandidate.numBank b ∨ (b=false ∧ TwoTableBoth.shared true j=true) then .empty
      else .branch false b (branchPlan b j)
  | _=>.empty

theorem candidate_gen_exact (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r) (b:Bool) (j:TwoTableLoop.Bank):
    (TwoTableCandidate.input T k B (B-1) emptyPrefix hR hr).stk (.gen (b,j))=
      denote N R r B k (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) (candidatePlan (.gen (b,j))):=by
  let V:=scaleWidth N B R r
  let u:=2*initialTwoKCount T k B
  let v:=initialTwoJCount T k B
  change TwoTableCandidate.blank (TwoTableBoth.input true B V (B-1) k u v T emptyPrefix hR hr).stk (b,j)=_
  by_cases h:(b,j)=TwoTableCandidate.numBank b
  · have e: candidatePlan (.gen (b,j))=.empty:=by simp [candidatePlan,h]
    rw [e,denote,h]
    cases b
    · rw [TwoTableCandidate.blank,Function.update_of_ne (by decide),Function.update_self]
    · rw [TwoTableCandidate.blank,Function.update_self]
  · have h0:(b,j)≠TwoTableCandidate.numBank false:=by cases b <;> simp_all [TwoTableCandidate.numBank]
    have h1:(b,j)≠TwoTableCandidate.numBank true:=by cases b <;> simp_all [TwoTableCandidate.numBank]
    unfold TwoTableCandidate.blank
    rw [Function.update_of_ne h1,Function.update_of_ne h0]
    have hh:branchPlan b j≠.raw (.field 10):=fun e=>h (branch_field10_only b j e)
    cases b
    · change (if TwoTableBoth.shared true j then [] else TwoTableBoth.branchIn false B V (B-1) k u T emptyPrefix hR hr [false] j)=_
      by_cases e:TwoTableBoth.shared true j
      · simp [candidatePlan,h,e,denote]
      · simp only [candidatePlan,h,false_or,true_and,e,ite_false,denote,Bool.false_eq_true]
        exact (branch_exact false B V (B-1) k u T hR hr j).trans (code_weight_eq N R r B V (B-1) k u 1 false _ _ hh)
    · simp only [candidatePlan,h,false_or,Bool.true_eq_false,false_and,ite_false,denote]
      exact (branch_exact true B V (B-1) k v T hR hr j).trans (code_weight_eq N R r B V (B-1) k v 1 true _ _ hh)
end SharpSparseBases.Algorithm.Binary.TwoFramePlanInitial
