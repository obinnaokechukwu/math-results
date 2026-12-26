module
public import SharpSparseBases.AlgorithmMachineRawScoreLayout

/-! Exact static alias inventory and physical frame facts. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawScore
set_option synthInstance.maxSize 1000

theorem prepAlias_cases (k : RawCompactPrep.Bank) (v : ScoreTerm.Bank) (h : prepAlias k=some v) :
    (k=.prep .count ∧ v=countBank) ∨
    (k=.prep .dpWire ∧ v=wireBank) ∨
    (k=.prep CompactPrep.widthBank ∧ v=zeroBank) ∨
    (k=.prep .offset ∧ v=offsetBank) ∨
    (k=.prep .queryWidth ∧ v=strideBank) := by
  cases k with
  | odo k=>simp [prepAlias] at h
  | prep k=>
    cases k with
    | core k=>
      cases k with
      | row k=>
        cases k with
        | entry k=>
          cases k <;> simp_all [prepAlias,CompactPrep.widthBank]
        | _=>simp [prepAlias] at h
      | _=>simp [prepAlias] at h
    | _=>simp_all [prepAlias]

theorem prep_frame_score (k : ScoreTerm.Bank)
    (hc:k≠countBank) (hw:k≠wireBank) (hz:k≠zeroBank) (ho:k≠offsetBank) (hs:k≠strideBank)
    (p : RawCompactPrep.Bank) : (Sum.inl k:Bank)≠prepSlot p := by
  intro e
  unfold prepSlot at e
  cases h:prepAlias p with
  | none=>rw [h] at e;cases e
  | some v=>
    rw [h] at e
    have hv:=Sum.inl.inj e
    rcases prepAlias_cases p v h with ⟨_,hv'⟩|⟨_,hv'⟩|⟨_,hv'⟩|⟨_,hv'⟩|⟨_,hv'⟩
    · exact hc (hv.trans hv')
    · exact hw (hv.trans hv')
    · exact hz (hv.trans hv')
    · exact ho (hv.trans hv')
    · exact hs (hv.trans hv')

theorem prep_frame_multiplier (k : SelectedMultiplier.Bank) (p : RawCompactPrep.Bank) :
    (Sum.inr (Sum.inr k):Bank)≠prepSlot p := by
  unfold prepSlot
  cases prepAlias p <;> intro e <;> cases e
theorem multiplier_frame_prep (k : RawCompactPrep.Bank) (p : SelectedMultiplier.Bank) :
    (Sum.inr (Sum.inl k):Bank)≠multiplierSlot p := by
  unfold multiplierSlot
  split <;> intro e <;> cases e
theorem multiplier_frame_score (k : ScoreTerm.Bank) (h:k≠multiplierBank)
    (p : SelectedMultiplier.Bank) : (Sum.inl k:Bank)≠multiplierSlot p := by
  unfold multiplierSlot
  split
  · intro e;exact h (Sum.inl.inj e)
  · intro e;cases e

theorem prep_alias_input (b w p a : ℕ) (caps q : Degree) (fs : List Factor)
    (k : RawCompactPrep.Bank) (v : ScoreTerm.Bank) (h : prepAlias k=some v) :
    (RawCompactPrep.input b w caps fs q).stk k=targetInput w p a v := by
  rcases prepAlias_cases k v h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem target_input_delta (w p a D off c : ℕ) (wire : List Bool) (k : ScoreTerm.Bank)
    (hc:k≠countBank) (hw:k≠wireBank) (ho:k≠offsetBank) (hs:k≠strideBank)
    (hm:k≠multiplierBank) :
    targetInput w p a k=(ScoreTerm.input D w off p c a wire).stk k := by
  cases k with
  | inr k=>
    cases k with
    | inr k=>cases k <;> rfl
    | inl k=>
      cases k with
      | mul k=>cases k <;> first | rfl | exact False.elim (hm rfl)
      | _=>rfl
  | inl k=>
    cases k with
    | inr k=>cases k <;> first | rfl | exact False.elim (ho rfl) | exact False.elim (hs rfl)
    | inl k=>
      cases k with
      | inr k=>cases k <;> first | rfl | exact False.elim (hc rfl)
      | inl k=>
        cases k with
        | core k=>cases k <;> first | rfl | exact False.elim (hw rfl)
        | _=>rfl

end SharpSparseBases.Algorithm.Binary.RawScore
