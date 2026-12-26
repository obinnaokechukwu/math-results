module

public import TrailingActualFiniteCoinBox

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Fix the genuine reply cut; enumerate table cells column-major.
Each finite cut-by-K box occupies the first cut*K stream coordinates. -/
def trailingColumnMajorStream (cut : Nat) (stream : Nat → Bool) : CoinTable :=
  fun stage offset => stream (offset * cut + stage)

def trailingColumnMajorPrefix (cut K : Nat) (bits : Fin (cut*K) → Bool) : CoinTable :=
  fun stage offset => if h : offset*cut+stage < cut*K then
    bits ⟨offset*cut+stage,h⟩ else false

theorem trailing_column_major_coord_lt {cut K stage offset : Nat}
    (hStage : stage < cut) (hOffset : offset < K) :
    offset * cut + stage < cut * K := by
  have h : offset * cut + stage < (offset+1) * cut := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left hStage _
  have upper : (offset+1) * cut ≤ K * cut :=
    Nat.mul_le_mul_right cut (Nat.succ_le_of_lt hOffset)
  exact Nat.lt_of_lt_of_le h (by simpa only [Nat.mul_comm K cut] using upper)

theorem trailing_column_major_prefix_agreement (cut K : Nat) (stream : Nat → Bool) :
    coinBoxAgreement cut K
      (trailingColumnMajorPrefix cut K (fun i => stream i.val))
      (trailingColumnMajorStream cut stream) := by
  intro stage offset hStage hOffset
  have ix := trailing_column_major_coord_lt hStage hOffset
  simp [trailingColumnMajorPrefix, trailingColumnMajorStream, ix]

theorem trailing_column_major_observation
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut K : Nat) (stream : Nat → Bool) (start : TrailingState p Q Sym Cmd)
    (hStart : start.work.header.nextCoin + K ≤ K) :
    runTrailingToReply M source
      (trailingColumnMajorPrefix cut K (fun i => stream i.val)) cut K start =
    runTrailingToReply M source (trailingColumnMajorStream cut stream) cut K start :=
  trailing_actual_first_cut_agrees_on_finite_coin_box M source _ _ cut K K start
    (trailing_column_major_prefix_agreement cut K stream) hStart

end TwoTapes.TrailingInput
