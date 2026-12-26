module
public import SharpSparseBases.AlgorithmTrialParameters
public import SharpSparseBases.AlgorithmSourcePrice
public import SharpSparseBases.WeightedUniformSource

@[expose] public section
namespace SharpSparseBases.Algorithm
open Filter Topology
open WeightedAsymptotic WeightedAsymptotic.Parameters
variable {d:ℕ}

theorem trial_envelopes_uniform (P:Parameters d) (Amax R Q:ℕ→ℝ) (H:P.FixedRange Amax)
    (hR:LogScale P.N R 1) (hQ:LogScale P.N Q 0) {ε η:ℝ}
    (hε:0<ε) (hε1:ε<1/4) (hη:0<η) :
    ∀ᶠ n in atTop,∀s:Current,P.allowed Amax n s→
      let P':=P.withCurrent (fun _=>s)
      P'.AllEnvelopes R Q ε η n ∧
      ((d+1:ℕ):ℝ)*P'.r n/(P'.L n*(P'.loss n)^4)≤
        η*P'.J n/P'.L n*(ε^2*P'.r n/(128*(P'.loss n)^2)) ∧
      ((∀i,1≤P'.b i n ∧ (P'.b i n:ℝ)≤P'.r n) ∧ 2/ε≤P'.g n*(P'.k ε n:ℝ)) := by
  let _ : Nonempty Current:=⟨⟨0,1,0⟩⟩
  apply eventual_uniform_choice' (P.allowed Amax) _ (P.allowed_exists Amax H)
  intro f hf
  have H' := P.inRange_withCurrent Amax H f hf
  filter_upwards [(P.withCurrent f).allEnvelopes_eventual H' R Q hR hQ hε hε1 hη,
    source_trial_list_price_eventual (P.withCurrent f) H' hε hη,
    trial_parameter_eventual (P.withCurrent f) H' hε (by linarith)] with n ha hl hp
  exact ⟨ha,hl,hp⟩

end SharpSparseBases.Algorithm
