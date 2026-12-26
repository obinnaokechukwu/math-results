module

public import TrailingOriginalGrossAccuracyRow
public import StagedRateParentChronology
public import ReciprocalSourceScaleSet

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource
open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic

/-- Bind the actual gross row to all canonical source children and the
same physical probe and billed-cap marginals. The true scale determines
the sample block count and error cutoff; the actual chronological
child geometry proves coverage without requiring an external index
certificate. No coin law appears in this step. -/
theorem trailing_original_canonical_gross_rows_from_actual_probes
    {p half H β DE le S samples : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple (p + 1)) Sym (Fin (p + 1) → Bool))
    (tables : Fin samples → CoinTable) (T K unit g mean : Nat)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (hK : 0 < K) (threshold : (2 * (2 ^ g - 1)) * mean ≤ K)
    (canonical : 2 * half = branching p (2 ^ DE))
    (leafSize : 4 * ((2 * half) * unit) = 2 ^ le)
    (queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = 2 ^ S)
    (covered : 2 ^ S + 2 ^ S ≤ T)
    (hg : 3 ≤ g) (hGranular : 7 + 2 * g ≤ le) (hLeaf : S / 2 ≤ le)
    (hHalf : 4 ≤ S / 2) (hEtaScale : 3 * (512 * (2 ^ g) ^ 2) ≤ S / 2)
    (words : Fin (p + 1) → Fin (2 ^ S) → Bool) (global : Nat → Fin (p + 1) → Nat)
    (marginal :
      let N := 2 ^ S
      let q := (2 * half) * unit
      let G := 2 ^ g
      let query := sourceLeafCommand global N (4 * q)
      let source := paperBinaryStoreCommands N T words query
      ∀ (v : Parent (2 * half) H) (j : Fin (2 * half)),
        let m := childWidth (2 * half) H (4 * q) v.1
        let lo := parentStart (2 * half) H (4 * q) N v + j.val * m
        let truth := sourceTrueSelectedTuple q (m / 64) query N lo
          (fun i => List.ofFn (words i))
        ∀ i : Fin (m / 64),
          (2 * G) * indexEventCount (fun d : Fin samples =>
            trailingDesignatedProbeWrong M source (tables d)
              (trailingSelectedAbsoluteOrdinal lo q (m / 64) i) K
              (trailingInitial initial) (truth i)) ≤ (G - 2) * samples)
    (meanUpper :
      let N := 2 ^ S
      let q := (2 * half) * unit
      let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
      sumFin (fun d : Fin samples => trailingCappedMeasuredCost M source (tables d)
        T K (trailingInitial initial)) ≤ mean * samples) :
    let q := (2 * half) * unit
    let cut := reciprocalSourceCutoffs p β DE le H g
    let cap (depth : Fin H) := cut.errors (sourceScaleAtParentDepth p DE le H depth)
    ∀ (v : Parent (2 * half) H) (j : Fin (2 * half)),
      samples ≤ (2 * (2 ^ g - 1)) *
        indexEventCount (fun d : Fin samples =>
          trailingActualCappedGrossAccurate M (tables d) T K q words global cap initial v j) := by
  intro q cut cap v j
  let N := 2 ^ S
  let G := 2 ^ g
  let m := childWidth (2 * half) H (4 * q) v.1
  let scale := sourceScaleAtParentDepth p DE le H v.1
  let E := reciprocalSourceBlocks g scale.val
  have hG : 2 ≤ G := by
    calc
      _ = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (show 1 ≤ g by omega)
  have scaleEq : scale.val = m := by
    let levels := rateChildDepth v
    show 2 ^ le * branching p (2 ^ DE) ^ levels =
      (2 * half) ^ levels * (4 * ((2 * half) * unit))
    calc
      _ = 2 ^ le * (2 * half) ^ levels :=
        congrArg (fun radix : Nat => 2 ^ le * radix ^ levels) canonical.symm
      _ = (2 * half) ^ levels * 2 ^ le := Nat.mul_comm _ _
      _ = _ := congrArg (fun width : Nat => (2 * half) ^ levels * width) leafSize.symm
  have localScale :=
    reciprocal_source_scales_exact_granularity p DE le H S g hGranular hLeaf hHalf hEtaScale scale
  have widthGrid : m = 64 * (2 * (E * G ^ 2)) := scaleEq.symm.trans localScale.2.2
  have sourcePositive : 0 < scale.val :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (2 : Nat))) localScale.1
  have hE : 0 < E := by
    apply Nat.pos_of_ne_zero
    intro zeroE
    have collapse : scale.val = 0 := by
      calc
        _ = _ := localScale.2.2
        _ = 0 := by
          show 64 * (2 * (E * G ^ 2)) = 0
          simp only [zeroE, Nat.zero_mul, Nat.mul_zero]
    exact (Nat.ne_of_gt sourcePositive) collapse
  have sampleSize : m / 64 = 2 * (E * G ^ 2) := by
    rw [widthGrid, Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
  have exactCap : cap v.1 = E * G ^ 2 - E * G := rfl
  have startShift :
      parentStart (2 * half) H (4 * q) N v + j.val * m + m =
        N + (parentStart (2 * half) H (4 * q) 0 v + j.val * m + m) := by
    unfold parentStart
    rw [Nat.zero_add]
    ac_rfl
  have childCovered : parentStart (2 * half) H (4 * q) N v + j.val * m + m ≤ T := by
    calc
      _ = _ := startShift
      _ ≤ N + ((2 * half) ^ H * (4 * q)) :=
        Nat.add_le_add_left (actual_rate_child_end_fits_query (4 * q) v j) N
      _ = N + N := congrArg (fun width : Nat => N + width) queryWidth
      _ ≤ _ := covered
  exact actual_trailing_fixed_input_censored_accuracy_row M tables T K q G E mean hG hE hK
    threshold words global cap initial zero v j sampleSize exactCap childCovered (marginal v j) meanUpper

end TwoTapes.TrailingInput
