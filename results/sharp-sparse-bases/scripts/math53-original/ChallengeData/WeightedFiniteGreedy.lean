module
public import ChallengeData.WeightedMoment
public import ChallengeData.WeightedGreedy

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases.WeightedGreedy

open WeightedMarked

variable {Row C:Type*} [Fintype Row] [DecidableEq Row] [Fintype C] [DecidableEq C]

theorem marked_greedy_finite {N b k g ell T:ℕ} (hN:0<N) (hk:2≤k) (hkb:k≤b)
    (hT:0<T) (hg:0<g) (he:0<ell)
    (hR:0<Fintype.card Row) (hC:0<Fintype.card C)
    (I:Row→Finset (Fin N)) (marks:Row→Fin N→Finset C)
    (hcard:∀x,(I x).card=T)
    (hm:∀x y,y∈I x→g≤(marks x y).card ∧ (marks x y).card≤2*g)
    (hdeg:∀x c,(markColumns (I x) (marks x) c).card≤ell)
    (ε q:ℝ) (hε0:0<ε) (hε1:ε<1) (hq:0<q)
    (hpen:(k.choose 2:ℝ)*(2*g*ell:ℕ)/T≤1/2)
    (hmoment:∀c,average (fun Y:Sample N b=>(Z k I marks Y c)^2)≤
      q*((Fintype.card Row:ℝ)*nuStar N b k T ell)^2) :
    ∃ Y:Sample N b,∃ rows:Finset Row,
      (rows.card:ℝ)*((1-ε)*(g:ℝ)*k)≤(coveredRows (fun x=>rowCover (I x) (marks x) Y) rows).card ∧
      ε^2*((g:ℝ)*T/ell)^2/(4*q*(Fintype.card C:ℝ))≤
        (coveredRows (fun x=>rowCover (I x) (marks x) Y) rows).card := by
  sorry

end SharpSparseBases.WeightedGreedy

