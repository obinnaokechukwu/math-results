module
public import SharpSparseBases.WeightedParameters

@[expose] public section
open Filter Topology
namespace SharpSparseBases.WeightedAsymptotic

/-- Sequence selection converts pointwise asymptotic estimates, valid for
every sequence of admissible current classes, to a uniform eventual bound.
No finiteness of the parameter alphabet is required. -/
theorem eventual_uniform_choice {A:Type*} (allowed good:ℕ→A→Prop)
    (hdefault:∀n,∃x,allowed n x)
    (h:∀ f:ℕ→A,(∀ᶠ n in atTop,allowed n (f n))→∀ᶠ n in atTop,good n (f n)) :
    ∀ᶠ n in atTop,∀ x,allowed n x→good n x := by
  classical
  have hf (n:ℕ) : ∃x,allowed n x ∧ ((∃y,allowed n y ∧ ¬good n y)→¬good n x) := by
    by_cases hb:∃y,allowed n y ∧ ¬good n y
    · obtain ⟨y,ha,hg⟩:=hb
      exact ⟨y,ha,fun _=>hg⟩
    · obtain ⟨y,ha⟩:=hdefault n
      exact ⟨y,ha,fun hn=>(hb hn).elim⟩
  let f : ℕ→A := fun n=>(hf n).choose
  have hallow : ∀ n,allowed n (f n) := fun n=>(hf n).choose_spec.1
  filter_upwards [h f (Filter.Eventually.of_forall hallow)] with n hgood x ha
  by_contra hbad
  exact ((hf n).choose_spec.2 ⟨x,ha,hbad⟩) hgood

/-- Only eventually nonempty admissible sets are needed. -/
theorem eventual_uniform_choice' {A:Type*} [Nonempty A] (allowed good:ℕ→A→Prop)
    (hdefault:∀ᶠ n in atTop,∃x,allowed n x)
    (h:∀ f:ℕ→A,(∀ᶠ n in atTop,allowed n (f n))→∀ᶠ n in atTop,good n (f n)) :
    ∀ᶠ n in atTop,∀ x,allowed n x→good n x := by
  classical
  let allowed' : ℕ→A→Prop := fun n x=>allowed n x ∨ (¬∃y,allowed n y)
  have hd : ∀n,∃x,allowed' n x := by
    intro n
    by_cases hh:∃x,allowed n x
    · obtain ⟨x,hx⟩:=hh;exact ⟨x,Or.inl hx⟩
    · exact ⟨Classical.choice inferInstance,Or.inr hh⟩
  apply (eventual_uniform_choice allowed' good hd ?_).mono
  · intro n hn x hx;exact hn x (Or.inl hx)
  · intro f hf
    apply h f
    filter_upwards [hdefault,hf] with n hd hf
    exact hf.resolve_right (by simpa using hd)

end SharpSparseBases.WeightedAsymptotic
