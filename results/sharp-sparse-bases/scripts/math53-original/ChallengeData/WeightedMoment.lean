module
public import ChallengeData.WeightedOrdinaryPair

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases.WeightedMarked

theorem marked_second_moment {Row:Type*} [Fintype Row] [DecidableEq Row]
    {N b k T ell r S:ℕ} (hN:0<N) (hk:0<k) (hkb:k≤b) (hT:0<T) (he:0<ell)
    (I Ic:Row→Finset (Fin N)) (Bad:Row→Finset Row)
    (hI:∀x,(I x).card=T) (hIc:∀x,(Ic x).card≤ell) (hsub:∀x,Ic x⊆I x)
    (hdeg:∀c,(Finset.univ.filter (fun y=>c∈I y)).card≤r*ell)
    (hmark:∀c,(Finset.univ.filter (fun y=>c∈Ic y)).card≤ell)
    (hbad:∀x,(Bad x).card≤S+1) (delta:ℝ) (hd:0≤delta)
    (hinter:∀x y,y∉Bad x→((I x∩I y).card:ℝ)≤T*delta) :
    average (fun Y:Sample N b=>(Zmark k I Ic Y)^2) ≤
    let R := (Fintype.card Row:ℝ)
    let nu := nuStar N b k T ell
    let tau := tauScale N b k T
    let D := (N:ℝ)/(b-k+1:ℕ)+k*tau*r*ell+(k+k^2*tau)*tau*T
    R*nu^2*Real.exp ((k:ℝ)^2*tau*delta)*(R+D)+
      R*(S+1:ℕ)*nu*k*Real.exp (2*Real.sqrt ((k:ℝ)*b*((T:ℝ)/N))) := by
  sorry

end SharpSparseBases.WeightedMarked

