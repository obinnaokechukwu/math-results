module
public import SharpSparseBases.AlgorithmMachineTwoFramePlanInitial

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFramePlanRepeat
open TwoFramePlanBranch TwoFramePlanInitial TwoCountJobs TwoScoreSource TwoTableLoopSource
set_option synthInstance.maxSize 10000
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

def argmaxPlan:RawArgmax.Bank→Key
  | .zero=>.zeroV
  | .raw (.inl q)=>if q=RawScoreLoop.denominatorBank then .denomOne else .empty
  | _=>.empty
def selectPlan:PrefixSelect.Bank→Key
  | .argmax j=>argmaxPlan j
  | _=>.empty
def repeatPlan:TwoPrefixRepeat.Bank→Key
  | .rankSeed=>.zeroN
  | .remaining=>.zeroB
  | .step (.inl (.core (.template j)))=>candidatePlan j.val
  | .step (.inr j)=>selectPlan j
  | _=>.empty

def plan:TwoInitializedPrefix.Bank→Key
  | .inl q=>initialPlan q
  | .inr q=>if (TwoInitializedPrefix.routeAlias q).isSome then .empty else repeatPlan q

variable {N R r:ℕ} {Z:Fin 0→Type}
theorem select_exact (N R r B k:ℕ) (tab:List Bool) (j:PrefixSelect.Bank):
    TwoPrefixStep.ready (scaleWidth N B R r) j=denote N R r B k tab (selectPlan j):=by
  cases j with
  | pre | temp=>rfl
  | argmax j=>
    cases j with
    | raw j=>cases j with
      | inl q=>
        by_cases e:q=RawScoreLoop.denominatorBank
        · subst q;rfl
        · change (if q=RawScoreLoop.denominatorBank then _ else [])=_
          simp [argmaxPlan,selectPlan,e,denote]
      | inr j=>cases j with
        | inl b=>cases b <;> rfl
        | inr b=>cases b <;> rfl
    | cmp j=>cases j with | arg j=>cases j <;> rfl | _=>rfl
    | token b=>cases b <;> rfl
    | _=>rfl

theorem template_exact (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r)
    (j:TwoCandidateRearm.Scratch):
    TwoCandidateCycle.template T k B (B-1) emptyPrefix hR hr j=
      denote N R r B k (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) (candidatePlan j.val):=by
  rcases j with ⟨j,hj⟩
  change (TwoTableCandidate.input T k B (B-1) emptyPrefix hR hr).stk j=_
  cases j with
  | gen q=>rcases q with ⟨b,j⟩;exact candidate_gen_exact T k B hR hr b j
  | weight b=>have e:TwoCandidateRearm.kept (.weight b)=true:=by cases b <;> decide
              rw [e] at hj
              cases hj
  | saved | scratch=>rfl

theorem repeat_exact (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r)
    (j:TwoPrefixRepeat.Bank):
    (TwoInitializedPrefix.blankFrame T k B hR hr).stk j=
      denote N R r B k (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) (repeatPlan j):=by
  cases j with
  | step j=>cases j with
    | inl j=>cases j with
      | core j=>cases j with
        | template j=>exact template_exact T k B hR hr j
        | _=>rfl
      | _=>rfl
    | inr j=>exact select_exact N R r B k _ j
  | _=>rfl

theorem exact_input (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r) (j:TwoInitializedPrefix.Bank):
    (TwoInitializedPrefix.input T k B hR hr).stk j=
      denote N R r B k (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) (plan j):=by
  cases j with
  | inl j=>exact initial_exact T k B hR hr j
  | inr j=>
    change (if (TwoInitializedPrefix.routeAlias j).isSome then [] else (TwoInitializedPrefix.blankFrame T k B hR hr).stk j)=_
    by_cases h:(TwoInitializedPrefix.routeAlias j).isSome
    · simp [h,plan,denote]
    · simpa only [h,ite_false,plan,Bool.false_eq_true] using repeat_exact T k B hR hr j
end SharpSparseBases.Algorithm.Binary.TwoFramePlanRepeat
