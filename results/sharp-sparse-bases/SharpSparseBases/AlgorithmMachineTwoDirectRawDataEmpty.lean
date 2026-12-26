module
public import SharpSparseBases.AlgorithmMachineTwoDirectRawDataAlias
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRawDataAlias
open SharpSparseBases.Algorithm TwoSampleRowSource TwoDirectRoundHost TwoDirectRoundRefresh
set_option linter.unusedSimpArgs false in
theorem persistent_empty {N C:ℕ} (T:TwoTable N C N) (x:Fin N) (j:H) (hk:keep j=true) (hr:dataRoute j=none):
    hostWords T x j=[]:=by
  have hno:∀k:P,(j,k)∉dataPairs:=by
    intro k h
    have e:=route_complete h
    rw [hr] at e
    contradiction
  cases j with
  | inl j=>
    cases j with
    | inner j=>cases j with
      | current=>exact False.elim (hno (seedKey .current) (by simp [dataPairs,TwoDirectRoundHost.currentKey,DynamicLoop.swap]))
      | round k=>rfl
      | list k=>cases k with
        | queue=>simp [keep,TwoDirectRoundHost.queueKey] at hk
        | count | rev=>rfl
        | child k=>cases k with
          | static f=>cases f with
            | incidence=>exact False.elim (hno (frontKey TwoOriginalFront.requests) (by simp [dataPairs,hostStatic]))
            | weights=>exact False.elim (hno (feedbackKey .weights) (by simp [dataPairs,hostStatic]))
            | D=>exact False.elim (hno (feedbackKey .D) (by simp [dataPairs,hostStatic]))
            | residual=>exact False.elim (hno TwoDirectRawDataAlias.residualKey (by simp [dataPairs,TwoDirectRoundHost.residualKey,DynamicLoop.swap,DynamicRound.residualBank]))
            | zeroNum=>exact False.elim (hno (feedbackKey .zeroNum) (by simp [dataPairs,hostStatic]))
            | zeroCount=>exact False.elim (hno (feedbackKey .zeroCount) (by simp [dataPairs,hostStatic]))
          | build k=>cases k <;> rfl
          | recount _ | inter _ | copySaved | copyRev=>rfl
    | queue | count | rev=>rfl
  | inr j=>cases j with
    | inl j=>cases j with
      | inl j=>cases j with
        | originalM=>exact False.elim (hno (frontKey TwoOriginalFront.marks) (by simp [dataPairs]))
        | dim=>exact False.elim (hno (.ready TwoOriginalReady.NKey) (by simp [dataPairs]))
        | _=>simp [keep] at hk
      | inr _=>simp [keep] at hk
    | inr j=>
      simp [keep] at hk
      rcases hk with rfl|rfl
      · exact False.elim (hno (seedKey .best) (by simp [dataPairs]))
      · exact False.elim (hno (seedKey .valid) (by simp [dataPairs]))
end SharpSparseBases.Algorithm.Binary.TwoDirectRawDataAlias
