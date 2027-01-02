module
public import Erdos1189.ManuscriptTableExistence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1189
open Filter
open scoped BigOperators Topology Classical

/-- The actual original simultaneous exact-size, literal cutoff
and reciprocal-mass assertion at every density in the interior.
The common physical table is constructed before k is selected;
the signed first crossing and optional adjustment are the actual
integer moduli construction. -/
theorem dense_construction : DenseConstruction := by
  intro ε he _hε
  obtain ⟨C,K,L,J,hEvent⟩:=manuscript_table_data_eventually ε he
  filter_upwards [hEvent] with x hx
  obtain ⟨P,M,⟨T⟩⟩:=hx
  let p:=M.labels.p
  let root:=p .root
  let s:=fun a v=>p (.code a v)
  let t:=fun i=>p (.switch i)
  let l:=retainedPrimeLevel P
  let large:=retainedLargeEmbedding P
  let u:=fun a:RetainedPrimeBin P=>rawPrimeBinEnd P a.val
  let Y:=⌊(x:ℝ)^K.delta⌋₊
  let X:=⌊(x:ℝ)^(1/2:ℝ)⌋₊
  let H:=⌊(x:ℝ)^K.lam⌋₊
  let V:=⌊(x:ℝ)^(2*K.mu)⌋₊
  let D:=⌊(x:ℝ)^K.mu⌋₊
  let c:=manuscriptCodeCounts P D
  let B:ℝ:=(x:ℝ)/(8*(Real.log (x:ℝ))^2)
  have hB:0≤B:=by dsimp [B];positivity
  have hLarge:(1-Real.log 2-ε)*(x:ℝ)≤
      ((supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p).card:ℝ):=
    (mul_le_mul_of_nonneg_right (by linarith : 1-Real.log 2-ε≤1-Real.log 2-ε/2)
      (Nat.cast_nonneg x)).trans T.hLarge
  exact rich_physical_dense_step (large:=large) (u:=u)
    Y H X V J (reservedPrimeLabels (x:ℝ) L).toFinset M.labels.roster
    T.baseTwo M.labels.roster_prime M.disjointBaseOptional T.hReserved
    T.hBound T.hSq T.hH T.hHX T.hVX T.hRequired p M.labels.injective M.labels.roster_contains
    root s t l D c T.hRoot T.hCode T.hRootSwitch T.hCodePrime T.hSwitchPrime
    T.hEndpoint T.hBin T.hRootProd T.hCodeProd T.hRootSwitchProd T.hCodePrimeProd T.hSwitchPrimeProd
    ε B hB (fun j=>(T.hFull j).le) T.hTuple T.hSmall hLarge T.hMass
    (fun w hw _=>T.hI w hw) T.hAdjust

end Erdos1189
