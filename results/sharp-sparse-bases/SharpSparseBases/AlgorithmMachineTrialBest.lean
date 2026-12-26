module
public import SharpSparseBases.AlgorithmMachineBestRaw
public import SharpSparseBases.AlgorithmMachineBitmap
public import SharpSparseBases.AlgorithmCandidateUnion
public import SharpSparseBases.AlgorithmFraction
import Mathlib.Tactic

/-! Actual source Trial comparator on serial physical data. The surviving
record contains its exact unreduced ratio fields and literal row/middle/
last/new-mark masks, ready for the next scan. The arithmetic comparison
retains the earliest trial on equal ratios. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TrialBest
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)

variable {d R N C:ℕ} {Z:Fin d→Type} [∀ i,DecidableEq (Z i)]

def trialPayload (order:∀i,List (Z i)) (w:ℕ) (f:Fraction)
    (r:Finset (Fin C)) (t:Trial (Fin C) (GridBox R N Z)):List Bool :=
  FieldParse.wire (bits w f.numerator.toNat)++FieldParse.wire (bits w f.denominator)++
    FieldParse.wire (Bitmap.mask t.box.rows)++
    ((List.ofFn fun i:Fin d=>i).flatMap fun i=>FieldParse.wire ((order i).map fun z=>decide (z∈t.box.middle i)))++
    FieldParse.wire (Bitmap.mask t.box.last)++FieldParse.wire (Bitmap.mask (newlyServed r t))

theorem fraction_value_nat (a:Fraction) (ha:0≤a.numerator) :
    a.value=(a.numerator.toNat:ℚ)/a.denominator := by
  unfold Fraction.value
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg ha).symm

theorem fraction_cross (a b:Fraction) (ha:0≤a.numerator) (hb:0≤b.numerator) :
    a.value≤b.value ↔ a.numerator.toNat*b.denominator≤b.numerator.toNat*a.denominator := by
  rw [fraction_value_nat a ha,fraction_value_nat b hb]
  exact RatioCompare.ratio_le_iff _ _ _ _ a.positive b.positive

theorem encoded_trial_best_one_tape (order:∀i,List (Z i)) (w:ℕ) (r:Finset (Fin C))
    (old fresh:Trial (Fin C) (GridBox R N Z)) (a b:Fraction)
    (ha:a.value=ratio r old) (hb:b.value=ratio r fresh)
    (ha0:0≤a.numerator) (hb0:0≤b.numerator)
    (han:a.numerator.toNat<2^w) (had:a.denominator<2^w) (hbn:b.numerator.toNat<2^w) (hbd:b.denominator<2^w)
    (hcross1:a.numerator.toNat*b.denominator<2^w) (hcross2:b.numerator.toNat*a.denominator<2^w) :
    let x:=trialPayload order w a r old
    let y:=trialPayload order w b r fresh
    ∃ z:TapeCfg BestRaw.Alphabet BestRaw.Phase BestRaw.Register,∃ t≤BestRaw.ordinaryClock w x y,
      TrCfg (BestRaw.state none none (BestRaw.terminalOwners w a.numerator.toNat a.denominator b.numerator.toNat b.denominator x y)) z ∧
      (BestRaw.terminalOwners w a.numerator.toNat a.denominator b.numerator.toNat b.denominator x y (.core .out))=
        (if ratio r old≤ratio r fresh then x else y) ∧
      Ticks (TM1.step (tr BestRaw.machine)) t
        (BestRaw.tapeInput (BestRaw.rawInput w a.numerator.toNat a.denominator b.numerator.toNat b.denominator x y)) z := by
  intro x y
  obtain ⟨z,t,ht,hrel,htr⟩:=BestRaw.encoded_one_tape w a.numerator.toNat a.denominator b.numerator.toNat b.denominator x y han had hbn hbd hcross1 hcross2
  refine ⟨z,t,ht,hrel,?_,htr⟩
  have he : ratio r old≤ratio r fresh ↔ a.numerator.toNat*b.denominator≤b.numerator.toNat*a.denominator := by rw [←ha,←hb];exact fraction_cross a b ha0 hb0
  change (if a.numerator.toNat*b.denominator≤b.numerator.toNat*a.denominator then x else y)=_
  by_cases h:ratio r old≤ratio r fresh
  · simp [h,he.mp h]
  · simp [h,(not_congr he).mp h]

end SharpSparseBases.Algorithm.Binary.TrialBest
