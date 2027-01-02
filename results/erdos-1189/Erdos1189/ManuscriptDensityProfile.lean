module
public import Erdos1189.ManuscriptTableExistence
public import Erdos1189.RichPhysicalDensityStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology BigOperators Classical

def DensityCountReceipt.weaken {x k M:ℕ} {δ D:ℝ} (A:DensityCountReceipt x k M δ) (h:δ≤D) :
    DensityCountReceipt x k M D where
  n:=A.n
  v:=A.v
  u:=A.u
  ξ:=A.ξ
  fraction_nonneg:=A.fraction_nonneg
  fraction_le_one:=A.fraction_le_one
  capacity:=A.capacity
  synchronized:=A.synchronized
  capacity_error:=A.capacity_error.trans h
  tuple_error:=A.tuple_error.trans h
  size_error:=A.size_error.trans h
  actual_count:=A.actual_count

/-- Actual finite count receipts from the same common physical table
for every fixed interior density and positive weight tolerance. The
chosen ε gets smaller with the demanded receipt tolerance, not by
changing any already selected physical parameter at a given x. -/
theorem manuscript_density_receipts (γ:ℝ) (hγ:0<γ) :
    ∀ δ:ℝ,0<δ→∀ k:ℕ→ℕ,∀ t:ℝ,0<t→t<1-Real.log 2→
      Tendsto (fun x:ℕ=>(k x:ℝ)/(x:ℝ)) atTop (𝓝 t)→
      ∀ᶠ x:ℕ in atTop,Nonempty (DensityCountReceipt x (k x)
        ((highCutoffRoster x γ).filter (fun S=>S.card=k x)).card δ) := by
  intro δ hδ k t ht htc hk
  let ε:=min (min (δ/4) (γ/2)) (min (t/4) ((1-Real.log 2-t)/4))
  have hε:0<ε:=by unfold ε;positivity
  have hεδ:ε≤δ/4:=(min_le_left _ _).trans (min_le_left _ _)
  have hεγ:ε≤γ/2:=(min_le_left _ _).trans (min_le_right _ _)
  have hεt:ε≤t/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hεc:ε≤(1-Real.log 2-t)/4:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C,K,L,J,hEvent⟩:=manuscript_table_data_eventually ε hε
  have hLo:= (tendsto_order.mp hk).1 ε (by linarith)
  have hHi:= (tendsto_order.mp hk).2 (1-Real.log 2-ε) (by linarith)
  have hLog:= (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 1 (1/ε))
  filter_upwards [hEvent,hLo,hHi,hLog,eventually_ge_atTop (2:ℕ)] with x hData hLo hHi hLog hx
  obtain ⟨P,M,⟨T⟩⟩:=hData
  let p:=M.labels.p
  let root:=p .root
  let s:=fun a v=>p (.code a v)
  let sw:=fun i=>p (.switch i)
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
  have hx0:0<(x:ℝ):=by exact_mod_cast (show 0<x by omega)
  have hB:0≤B:=by unfold B;positivity
  have hL1:1≤Real.log (x:ℝ):=(le_max_left _ _).trans hLog
  have hLε:1/ε≤Real.log (x:ℝ):=(le_max_right _ _).trans hLog
  have hBsmall:B≤ε*(x:ℝ):=by
    have hh:1≤Real.log (x:ℝ)*ε:=(div_le_iff₀ hε).mp hLε
    have hh2:=mul_le_mul_of_nonneg_right hh (show 0≤Real.log (x:ℝ) by linarith)
    unfold B
    apply (div_le_iff₀ (by positivity)).mpr
    have hh3:=mul_le_mul_of_nonneg_right (show 1≤8*ε*(Real.log (x:ℝ))^2 by nlinarith) hx0.le
    nlinarith
  have hLarge:(1-Real.log 2-ε)*(x:ℝ)≤
      ((supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p).card:ℝ):=
    (mul_le_mul_of_nonneg_right (by linarith : 1-Real.log 2-ε≤1-Real.log 2-ε/2)
      (Nat.cast_nonneg x)).trans T.hLarge
  have hkLo:ε*(x:ℝ)≤(k x:ℝ):=((lt_div_iff₀ hx0).mp hLo).le
  have hkHi:(k x:ℝ)≤(1-Real.log 2-ε)*(x:ℝ):=((div_lt_iff₀ hx0).mp hHi).le
  obtain ⟨R⟩:=rich_physical_density_step (large:=large) (u:=u)
    Y H X V J (reservedPrimeLabels (x:ℝ) L).toFinset M.labels.roster
    T.baseTwo M.labels.roster_prime M.disjointBaseOptional T.hReserved
    T.hBound T.hSq T.hH T.hHX T.hVX T.hRequired p M.labels.injective M.labels.roster_contains
    root s sw l D c T.hRoot T.hCode T.hRootSwitch T.hCodePrime T.hSwitchPrime
    T.hEndpoint T.hBin T.hRootProd T.hCodeProd T.hRootSwitchProd T.hCodePrimeProd T.hSwitchPrimeProd
    ε B hB (fun j=>(T.hFull j).le) T.hTuple T.hSmall hLarge T.hMass
    (fun w hw _=>T.hI w hw) T.hAdjust γ hε (by linarith) hx hBsmall T.hTuples T.hFullUpper
    (k x) hkLo hkHi
  exact ⟨R.weaken (by linarith)⟩

/-- The paper's actual weight-restricted fixed-density limit. -/
theorem cutoff_density_high_profile (γ:ℝ) (hγ:0<γ) :
    CutoffDensityProfile (fun x=>highCutoffRoster x γ):=
  density_profile_of_receipts _ (fun _x=>filter_subset _ _) (manuscript_density_receipts γ hγ)

/-- The paper's unrestricted fixed-density limit for the actual count. -/
theorem cutoff_density_profile : CutoffDensityProfile cutoffRoster:=
  unrestricted_density_profile_of_high_receipts 1 (manuscript_density_receipts 1 (by norm_num))

end Erdos1189
