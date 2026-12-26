module

public import StagedDecoderReplay

@[expose] public section

namespace TwoTapes.StagedDecoder

abbrev FiniteCoinBox (stages ticks : Nat) := Fin stages → Fin ticks → Bool

def restrictCoinBox (stages ticks : Nat) (coins : CoinTable) : FiniteCoinBox stages ticks :=
  fun o j => coins o.val j.val

def extendCoinBox {stages ticks : Nat} (box : FiniteCoinBox stages ticks) : CoinTable :=
  fun o j => if ho : o < stages then if hj : j < ticks then box ⟨o, ho⟩ ⟨j, hj⟩ else false else false

def coinBoxAgreement (stages ticks : Nat) (coins other : CoinTable) : Prop :=
  ∀ o j, o < stages → j < ticks → coins o j = other o j

theorem restrict_extend_coin_agreement (stages K : Nat) (coins : CoinTable) :
    coinBoxAgreement stages K coins (extendCoinBox (restrictCoinBox stages K coins)) := by
  intro o j ho hj
  simp only [extendCoinBox, restrictCoinBox, dite_eq_left ho, dite_eq_left hj]

end TwoTapes.StagedDecoder
