module
public import Erdos1189.OriginalTypeTrace
public import Erdos1189.ConstructionMultiplierSets

@[expose] public section
namespace Erdos1189
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I]
  {b:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

noncomputable def actualMandatoryCount (Y H:ℕ) (A:ConstructionType large u x) : ℕ :=
  (mandatoryPatternMultipliers Y H A).card

def actualFullCount (Y H:ℕ) (A:ConstructionType large u x) : ℕ :=
  (actualPatternMultipliers Y H A).card

omit [Fintype I] in
theorem actualMandatoryCount_le (Y H:ℕ) (A:ConstructionType large u x) :
    actualMandatoryCount Y H A≤actualFullCount Y H A :=
  Finset.card_le_card (Finset.filter_subset _ _)

omit [Fintype I] in
theorem actualPatternMultipliers_one (Y H:ℕ) (A:ConstructionType large u x)
    (hH:1≤H) (hu:0<∏ a∈A.val,u a) :
    1∈actualPatternMultipliers Y H A := by
  have hdiv:1≤x/(∏ a∈A.val,u a):=(Nat.one_le_div_iff hu).mpr A.property.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,le_min hH hdiv⟩,one_dvd _⟩

omit [Fintype I] in
/-- Every actual pattern type begins with at least the mandatory
multiplier 1, as required by the original control proof. -/
theorem actualMandatoryCount_pos (Y H:ℕ) (A:ConstructionType large u x)
    (hH:1≤H) (hu:∀ a,0<u a) : 0<actualMandatoryCount Y H A := by
  have h1:=actualPatternMultipliers_one Y H A hH (Finset.prod_pos (fun a _=>hu a))
  exact Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨h1,Or.inl rfl⟩⟩

/-- The prefix-dependent switch row counts never exceed the true
full-multiplicity switch counts. -/
theorem constructionWstar_mono (w v:ConstructionType large u x→ℕ)
    (h:∀ A,w A≤v A) (j:Fin b) :
    constructionWstar w j≤constructionWstar v j := by
  rw [constructionWstar_sum,constructionWstar_sum]
  exact Finset.sum_le_sum (fun A _=>h A.val)

/-- The literal trace of original pattern multiplicities, with
mandatory and full rosters as its exact endpoints. At every
intermediate step, the spare-switch count bound is inherited
from the full roster and all type counts remain positive. -/
theorem actual_pattern_trace (Y H D:ℕ) (hH:1≤H) (hu:∀ a,0<u a)
    (hFull:∀ j,constructionWstar (actualFullCount (large:=large) (u:=u) (x:=x) Y H) j+1≤D) :
    ∃ n:ℕ,∃ w:ℕ→ConstructionType large u x→ℕ,
      w 0=actualMandatoryCount Y H ∧ w n=actualFullCount Y H ∧
      (∀ i A,0<w i A ∧ actualMandatoryCount Y H A≤w i A ∧ w i A≤actualFullCount Y H A) ∧
      (∀ i j,constructionWstar (w i) j+1≤D) ∧
      (∀ i<n,∃ A,w (i+1)=increaseType (w i) A) := by
  obtain ⟨n,w,h0,hN,hbounds,hStep⟩:=original_type_trace_exists
    (actualMandatoryCount (large:=large) (u:=u) (x:=x) Y H)
    (actualFullCount (large:=large) (u:=u) (x:=x) Y H) (fun A=>actualMandatoryCount_le Y H A)
  refine ⟨n,w,h0,hN,?_ ,?_ ,hStep⟩
  · intro i A
    have h:=hbounds i A
    exact ⟨(actualMandatoryCount_pos Y H A hH hu).trans_le h.1,h.1,h.2⟩
  · intro i j
    exact (Nat.add_le_add_right (constructionWstar_mono _ _ (fun A=>(hbounds i A).2) j) 1).trans (hFull j)

end Erdos1189
