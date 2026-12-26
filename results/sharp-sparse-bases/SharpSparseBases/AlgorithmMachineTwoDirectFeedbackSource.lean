module
public import SharpSparseBases.AlgorithmTwoDirectOuter
public import SharpSparseBases.AlgorithmMachineRoundFeedbackSource
public import SharpSparseBases.AlgorithmMachineTwoFixedRowHost

/-! Exact direct finite-50 feedback semantics. All three candidate
families mark every served target, not merely a subset. Residual
relabel maps exactly the actual original request mask, so the physical
recount/earliest-ratio controller can be reused without changing the
algorithm's chosen trial or residual. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectFeedback
open SharpSparseBases.Algorithm
variable {N R r:ℕ}
theorem sample_marks (T:TwoTable R r N) (t:TwoTrial R r N)
    (ht:t∈directSampleTrials T):
    t.marks=FiniteFifty.pairCover T t.box.rows t.box.last:=by
  unfold directSampleTrials at ht
  obtain ⟨b,_,hb⟩:=List.mem_flatMap.mp ht
  obtain ⟨k,_,hk⟩:=List.mem_flatMap.mp hb
  dsimp only at hk
  split at hk
  · simp at hk
  · obtain ⟨q,_,hq⟩:=List.mem_filterMap.mp hk
    unfold directSampleTrial at hq
    cases h:selectedTwoSample T (twoInitialWeight T (k+1) (b+1)) (k+1) (b+1) with
    | none=>simp [h] at hq
    | some w=>
      simp [h] at hq
      subst t
      exact pairCover_twoRows T w _
theorem pivot_marks (T:TwoTable R r N) (t:TwoTrial R r N)
    (ht:t∈directPivotTrials T):
    t.marks=FiniteFifty.pairCover T t.box.rows t.box.last:=by
  unfold directPivotTrials at ht
  obtain ⟨p,_,hp⟩:=List.mem_flatMap.mp ht
  obtain ⟨s,_,hs⟩:=List.mem_filterMap.mp hp
  simp only [pivotCandidate] at hs
  split at hs
  · simp at hs
  · simp only [Option.some.injEq] at hs
    subst t
    ext a
    rw [FiniteFifty.mem_pairCover]
    constructor
    · intro ha
      obtain ⟨y,hy,hc⟩:=Finset.mem_biUnion.mp ha
      obtain ⟨x,hx⟩:=(Finset.mem_filter.mp hc).2
      obtain ⟨hx,hcell⟩:=Finset.mem_filter.mp hx
      have he:= (mem_solvedGrid T a x emptyMiddle y).mp hcell
      exact ⟨x,hx,he ▸ hy⟩
    · rintro ⟨x,hx,hy⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨T.F x a emptyMiddle,hy,?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,Finset.mem_filter.mpr ⟨hx,by simp⟩⟩⟩
theorem singleton_marks (T:TwoTable R r N) (x:Fin R) (t:TwoTrial R r N)
    (ht:t∈directSingleTrials T x):
    t.marks=FiniteFifty.pairCover T t.box.rows t.box.last:=by
  obtain ⟨a,rfl⟩:=List.mem_ofFn.mp ht
  ext c
  rw [FiniteFifty.mem_pairCover]
  simp only [twoBox,Finset.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨x,rfl,rfl⟩
  · rintro ⟨z,hz,h⟩
    subst z
    exact T.injective_target x emptyMiddle h
theorem direct_marks (T:TwoTable R r N) (x:Fin R) (t:TwoTrial R r N)
    (ht:t∈directTrials T x):
    t.marks=FiniteFifty.pairCover T t.box.rows t.box.last:=by
  unfold directTrials at ht
  rcases List.mem_append.mp ht with h|h
  · rcases List.mem_append.mp h with h|h
    · exact sample_marks T t h
    · exact pivot_marks T t h
  · exact singleton_marks T x t h
theorem boxCovers_pair (T:TwoTable R r N) (B:TwoBox R N) (c:Fin r):
    boxCovers (solvedGrid T) B c ↔ c∈FiniteFifty.pairCover T B.rows B.last:=by
  rw [FiniteFifty.mem_pairCover]
  constructor
  · rintro ⟨x,hx,z,hz,y,hy,h⟩
    have e:z=emptyMiddle:=Subsingleton.elim _ _
    subst z
    have he: y=T.F x c emptyMiddle := (mem_solvedGrid T c x emptyMiddle y).mp h
    exact ⟨x,hx,he ▸ hy⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,hx,emptyMiddle,fun i=>Fin.elim0 i,T.F x c emptyMiddle,hy,by simp [mem_solvedGrid]⟩
theorem residual_marks (T:TwoTable N r N) (x:Fin N) (S:Finset (Fin r))
    (t:TwoTrial N r N) (ht:t∈directResidualTrials T x S) (c:Fin r):
    c∈t.marks ↔ c∈S ∧ boxCovers (solvedGrid T) t.box c:=by
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp ht
  change c∈q.marks.map _ ↔ _
  rw [direct_marks (relabelTwo T S) x q hq,Finset.mem_map]
  change (∃ a,a∈FiniteFifty.pairCover (relabelTwo T S) q.box.rows q.box.last ∧ S.orderEmbOfFin rfl a=c) ↔
    c∈S ∧ boxCovers (solvedGrid T) q.box c
  rw [boxCovers_pair]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨S.orderEmbOfFin_mem rfl a,(FiniteFifty.mem_pairCover T _ _ _).mpr
      ((FiniteFifty.mem_pairCover (relabelTwo T S) _ _ _).mp ha)⟩
  · rintro ⟨hc,hcover⟩
    have h:c∈Finset.image (S.orderEmbOfFin rfl) Finset.univ:=by simpa using hc
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp h
    exact ⟨a,(FiniteFifty.mem_pairCover (relabelTwo T S) _ _ _).mpr
      ((FiniteFifty.mem_pairCover T _ _ _).mp hcover),rfl⟩
end SharpSparseBases.Algorithm.Binary.TwoDirectFeedback
