module
public import SharpSparseBases.AlgorithmMachineCountCoefficientTape

/-! # Exact conditional coefficient source endpoint
A valid queried degree has a unique first canonical key; the selected
offset depends only on degree keys and not on future numeric rows.
The ordinary machine computes the actual source coefficient numerator. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CountCoefficient
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)

theorem offset_exists (q : Degree) (keys : List Degree) (h : q∈keys) :
    ∃ i, CoeffLoop.degreeOffset q keys=some i := by
  induction keys with
  | nil=>simp at h
  | cons d ds ih=>
    by_cases he:d=q
    · exact ⟨0,by simp [CoeffLoop.degreeOffset,he]⟩
    · obtain ⟨i,hi⟩:=ih (by simpa [he,Ne.symm he] using h)
      exact ⟨i+1,by simp [CoeffLoop.degreeOffset,he,hi]⟩

theorem source_split (caps : Degree) (fs : List Factor) (q : Degree) (i : ℕ)
    (hi : CoeffLoop.degreeOffset q (degrees caps)=some i) :
    ∃ s, CoeffLoop.splitTable q (coefficientDP caps fs)=some s ∧ s.pre.length=i := by
  have h:=CoeffLoop.splitTable_degreeOffset q (coefficientDP caps fs)
  rw [FactorLoop.coefficientDP_keys,hi] at h
  cases hs:CoeffLoop.splitTable q (coefficientDP caps fs) with
  | none=>simp [hs] at h
  | some s=>exact ⟨s,rfl,by simpa [hs] using h⟩

theorem actual_numerator_one_tape (S : Sample) (caps q : Degree) (T W M i : ℕ)
    (hi : CoeffLoop.degreeOffset q (degrees caps)=some i)
    (hT : ∀ f∈aggregate S,f.length≤2^T) (hW : ∀ f∈aggregate S,∀ m∈f,m.2≤2^W)
    (hM : ∀ f∈aggregate S,f.length≤M) :
    let fs:=aggregate S
    let w:=FactorLoop.commonWidth fs T W
    let D:=(degrees caps).length
    let off:=i*w
    let wire:=FactorLoop.rawDPWire w caps fs
    let L:=inputLength D w off wire
    ∃ z : TapeCfg Alphabet Phase Register,∃ t≤clock w D M fs.length off L,
      TrCfg (output w (encodeRow w (coefficientDP caps fs)) (bits w (conditionalNumerator S caps q))) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L (input D w off wire)) z := by
  intro fs w D off wire L
  obtain ⟨s,hs,he⟩:=source_split caps fs q i hi
  obtain ⟨z,t,ht,hr,hstep⟩:=encoded_one_tape caps fs T W M hT hW hM q s hs
  rw [he] at ht hstep
  exact ⟨z,t,ht,hr,hstep⟩

end SharpSparseBases.Algorithm.Binary.CountCoefficient
