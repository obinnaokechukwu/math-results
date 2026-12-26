module

public import TrailingLiteralAmbientCappedMean
public import TrailingSerialPureFairOperationalMean
public import TrailingSerialOperationalMeanTimeoutLink

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.AdaptiveCube FairPrefixMasks FairRationalCut

private theorem normalized_billed_ratio_le (w c a d : Nat)
    (hc : 0 < c) (hd : 0 < d) (cross : w*d ≤ c*a) :
    mkRat w c ≤ mkRat a d := by
  apply Rat.not_lt.mp
  intro wrong
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div] at wrong
  change (a : Rat)/(d : Rat) < (w : Rat)/(c : Rat) at wrong
  have moved := (Rat.lt_div_iff (Rat.natCast_lt_natCast.mpr hc)).mp wrong
  have eq : ((a : Rat)/(d : Rat))*(c : Rat) = ((a*c : Nat) : Rat)/(d : Rat) := by
    simp only [Rat.div_def, Rat.natCast_mul]
    rw [Rat.mul_assoc, Rat.mul_comm ((d : Rat)⁻¹) (c : Rat), ← Rat.mul_assoc]
  rw [eq] at moved
  have impossible := (Rat.div_lt_iff (Rat.natCast_lt_natCast.mpr hd)).mp moved
  have bad : a*c < w*d := Rat.natCast_lt_natCast.mp (by
    rw [Rat.natCast_mul w d]
    exact impossible)
  exact (Nat.not_lt.mpr (by simpa only [Nat.mul_comm c a] using cross)) bad

/-- An actual finite ambient product debit for this fixed original source
gives the same source's fair expected-work lower cut. This does not
assume that a timeout is a wrong reply, or that the source halts. -/
theorem trailing_original_expected_lower_of_literal_ambient_debit
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (T K W C : Nat) (ini : TrailingState p Q Sym Cmd)
    (reset : ini.work.header.nextCoin = 0) (cpos : 0 < C)
    (paid : let population := words (T*K)
      W * population.length ≤ C *
        sumFin (fun d : Fin population.length =>
          trailingCappedMeasuredCost M source (trailingLiteralAmbientCoinTable T population d)
            T K ini))
    (r : Rat) (hr : r < mkRat W C) :
    (cutSeries (fun k => rationalMaskOuterCost
      (pureSerialTimeoutEvent M source T 0 ini k))).lower r := by
  let population := words (T*K)
  let score := scoreTotal (fun w => originalOutcomeCost K
    (runTrailingSerialToReply M source (readAt w) T K 0 ini)) (words K)
  let rectangular := scoreTotal (fun w => originalOutcomeCost K
    (runTrailingToReply M source (fun x y => readAt w (y*T+x)) T K ini)) population
  have wordLength (n : Nat) : (words n).length = 2^n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [words, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]
  have countEq : population.length = 2^(T*K) := wordLength (T*K)
  have debit : W*2^(T*K) ≤ C*rectangular := by
    change W*population.length ≤ C*sumFin (fun d : Fin population.length =>
      trailingCappedMeasuredCost M source (trailingLiteralAmbientCoinTable T population d) T K ini) at paid
    have lo : W*2^(T*K) ≤ W*population.length :=
      Nat.le_of_eq (congrArg (fun z : Nat => W*z) countEq.symm)
    have hi : C*sumFin (fun d : Fin population.length =>
        trailingCappedMeasuredCost M source (trailingLiteralAmbientCoinTable T population d) T K ini) ≤
        C*rectangular :=
      Nat.le_of_eq (congrArg (fun value : Nat => C*value)
        (trailing_literal_ambient_measured_capped_sum_eq_score_total M source T K ini population))
    exact Nat.le_trans lo (Nat.le_trans paid hi)
  have exactScore : score*2^(T*K) = rectangular*2^K :=
    trailing_actual_finite_capped_cost_sum M source T K ini reset
  have multiplied : (W*2^K)*2^(T*K) ≤ (C*score)*2^(T*K) := by
    calc
      (W*2^K)*2^(T*K) = (W*2^(T*K))*2^K := by ac_rfl
      _ ≤ (C*rectangular)*2^K := Nat.mul_le_mul_right _ debit
      _ = (C*score)*2^(T*K) := by rw [Nat.mul_assoc, ← exactScore, ← Nat.mul_assoc]
  have cross : W*2^K ≤ C*score :=
    (Nat.mul_le_mul_right_iff (Nat.two_pow_pos (T*K))).mp multiplied
  have scoreEq : serialClippedRuntimeMeanRat M source T K ini = mkRat score (2^K) := by
    rw [serialClippedRuntimeMeanRat_eq_word_sum]
    let intPay (w : List Bool) : Int :=
      match runTrailingSerialToReply M source (readAt w) T K 0 ini with
      | none => Int.ofNat K
      | some out => Int.ofNat out.2.length
    let billed (w : List Bool) : Nat :=
      originalOutcomeCost K (runTrailingSerialToReply M source (readAt w) T K 0 ini)
    have billing (w : List Bool) : intPay w = Int.ofNat (billed w) := by
      unfold intPay billed
      cases runTrailingSerialToReply M source (readAt w) T K 0 ini with
      | none => rfl
      | some out => cases out; rfl
    have sumBilling (ws : List (List Bool)) :
        (ws.map intPay).sum = Int.ofNat ((ws.map billed).sum) := by
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        change intPay w + (ws.map intPay).sum =
          Int.ofNat (billed w + (ws.map billed).sum)
        calc
          _ = Int.ofNat (billed w) + Int.ofNat ((ws.map billed).sum) := by
            rw [billing w, ih]
          _ = _ := rfl
    change mkRat ((words K).map intPay).sum (2^K) =
      mkRat (Int.ofNat ((words K).map billed).sum) (2^K)
    exact congrArg (fun tally : Int => mkRat tally (2^K)) (sumBilling (words K))
  have meanLower : mkRat W C ≤ serialClippedRuntimeMeanRat M source T K ini := by
    rw [scoreEq]
    exact normalized_billed_ratio_le W C score (2^K) cpos (Nat.two_pow_pos K) cross
  have cappedStrict : r < serialClippedRuntimeMeanRat M source T K ini :=
    Rat.not_le.mp (fun denied => (Rat.not_le.mpr hr) (Rat.le_trans meanLower denied))
  have member := (pureSerialCappedMean_lower_iff_operational M source T K ini r).mpr cappedStrict
  change (cutSeries (fun depth => rationalMaskOuterCost
      (pureSerialTimeoutEvent M source T 0 ini depth))).lower r
  rw [pureSerialTailExpectation_eq_iSup M source T 0 ini]
  exact le_iSup (fun k => pureSerialCappedMean M source T 0 ini k (0+k)) K r
    (by simpa only [Nat.zero_add] using member)

end TwoTapes.TrailingInput
