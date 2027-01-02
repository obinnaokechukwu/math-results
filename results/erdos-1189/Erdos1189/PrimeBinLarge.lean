module
public import Erdos1189.PrimeBinReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology BigOperators

theorem retainedLargeEmbedding_range (P:PrimeBinParameters) (a:RetainedPrimeBin P) :
    (∃ j,retainedLargeEmbedding P j=a) ↔
      ∃ i:Fin (geometricBinCount P.mid P.hi P.β),a.val=Sum.inr i := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨((retainedLargeIndex P).orderIsoOfFin rfl j).val,rfl⟩
  · rintro ⟨i,hi⟩
    have hm:i∈retainedLargeIndex P:=mem_filter.mpr ⟨mem_univ _,by rw [←hi];exact a.property⟩
    let j:=((retainedLargeIndex P).orderIsoOfFin rfl).symm ⟨i,hm⟩
    refine ⟨j,Subtype.ext ?_⟩
    change Sum.inr ((retainedLargeIndex P).orderIsoOfFin rfl j).val=a.val
    rw [show ((retainedLargeIndex P).orderIsoOfFin rfl j).val=i from congrArg Subtype.val
      (((retainedLargeIndex P).orderIsoOfFin rfl).apply_symm_apply ⟨i,hm⟩)]
    exact hi.symm

theorem retainedPrimeLabel_large (P:PrimeBinParameters) (a:RetainedPrimeBin P)
    (q:RetainedPrimeCode P a) :
    (∃ j,retainedLargeEmbedding P j=a)↔P.mid<(retainedPrimeLabel P a q:ℝ) := by
  rw [retainedLargeEmbedding_range]
  have hp:retainedPrimeLabel P a q∈rawPrimeBin P a.val:=
    roundedBin_subset _ _ _ (retainedPrimeLabel_mem P a q)
  rcases ha:a.val with j|j
  · have hpm:retainedPrimeLabel P a q∈geometricBinPrimes P.lo P.mid P.β P.reserve j.val:=by
      simpa [rawPrimeBin,ha] using hp
    have h:= (geometricBinPrimes_spec P.lo P.mid P.β P.reserve j.val
      (retainedPrimeLabel P a q) P.lo_pos P.lo_mid P.ratio_gt).mp hpm
    constructor
    · rintro ⟨i,hi⟩;cases hi
    · exact fun hbad=>False.elim ((not_lt_of_ge h.2.2.2.1) hbad)
  · have hpm:retainedPrimeLabel P a q∈geometricBinPrimes P.mid P.hi P.β P.reserve j.val:=by
      simpa [rawPrimeBin,ha] using hp
    have h:= (geometricBinPrimes_spec P.mid P.hi P.β P.reserve j.val
      (retainedPrimeLabel P a q) (P.lo_pos.trans_le P.lo_mid) P.mid_hi P.ratio_gt).mp hpm
    have hP:P.mid≤P.mid*P.β^j.val:=by
      simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ P.ratio_gt.le (n:=j.val)) (P.lo_pos.le.trans P.lo_mid)
    exact ⟨fun _=>hP.trans_lt h.2.2.1,fun _=>⟨j,rfl⟩⟩

/-- For the retained large roster to be empty, the entire original
large interval would have to be reserved or actually discarded. -/
theorem noRetainedLarge_mass (P:PrimeBinParameters) (h:(retainedLargeIndex P).card=0) :
    primeBinReciprocal (primeListInterval P.mid P.hi)≤
      primeBinReciprocal P.reserve+primeBinReciprocal (droppedBinPrimes P) := by
  have hSub:primeListInterval P.mid P.hi⊆P.reserve∪droppedBinPrimes P:=by
    intro p hp
    have hP:=(primeListInterval_mem (P.lo_pos.le.trans P.lo_mid) (P.lo_pos.le.trans (P.lo_mid.trans P.mid_hi))).mp hp
    rcases actualBinPrime_coverage P hP.1 (P.lo_mid.trans_lt hP.2.1) hP.2.2 with h1|h2|⟨a,q,hq⟩
    · exact mem_union_left _ h1
    · exact mem_union_right _ h2
    · have hh:P.mid<(retainedPrimeLabel P a q:ℝ):=by rw [hq];exact hP.2.1
      obtain ⟨j,_⟩:=(retainedPrimeLabel_large P a q).mpr hh
      exact False.elim (by have :=j.isLt;omega)
  exact (primeBinReciprocal_mono hSub).trans (primeBinReciprocal_union_le _ _)

/-- The genuine retained large-bin roster is eventually nonempty,
since the original large prime interval has fixed positive Mertens
mass and both actual losses vanish. -/
theorem actualPrimeBin_large_eventually (δ α b θ a₀ a₁:ℝ) (h:ℕ) (L:List ℝ)
    (hδ:0<δ) (hδα:δ≤α) (hαb:α<b) (hθ:0<θ) (hh:0<h)
    (ha₀:0<a₀) (ha₁:0<a₁) (hL:∀ d∈L,0<d) :
    ∀ᶠ x:ℝ in atTop,∀ (P:PrimeBinParameters),
      P.lo=x^δ→P.mid=x^α→P.hi=x^b→P.β=1+θ→P.threshold=⌈x^(δ/2)⌉₊→P.h=h→
      P.reserve=actualBinReserve x a₀ a₁ L→0<(retainedLargeIndex P).card := by
  obtain ⟨C,hC,hM⟩:=primePowerInterval_reciprocal_error
  have hα:0<α:=hδ.trans_le hδα
  have hb:0<b:=hα.trans hαb
  let d:=Real.log (b/α)
  have hd:0<d:=Real.log_pos ((lt_div_iff₀ hα).mpr (by simpa using hαb))
  have hE:Tendsto (fun x:ℝ=>C/(α*Real.log x)+C/(b*Real.log x)) atTop (𝓝 0):=by
    have h1:Tendsto (fun x:ℝ=>C/(α*Real.log x)) atTop (𝓝 0):=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.const_mul_atTop hα)
    have h2:Tendsto (fun x:ℝ=>C/(b*Real.log x)) atTop (𝓝 0):=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.const_mul_atTop hb)
    simpa using h1.add h2
  have hD:=actualPrimeBin_loss_eventually δ α b θ h hδ hδα hαb.le hθ hh (d/4) (by positivity)
  have hR:∀ᶠ x:ℝ in atTop,primeBinReciprocal (actualBinReserve x a₀ a₁ L)<d/4:=
    (tendsto_order.mp (actualBinReserve_reciprocal_tendsto a₀ a₁ L ha₀ ha₁ hL)).2 _ (by positivity)
  filter_upwards [hD,hR,(tendsto_order.mp hE).2 (d/4) (by positivity),
      eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop hα).eventually_ge_atTop 2] with x hD hR hE hx hxα
  intro P hlo hmid hhi hRatio hTh hDim hReserve
  by_contra! hz
  have hz0:(retainedLargeIndex P).card=0:=by omega
  have hUp:=noRetainedLarge_mass P hz0
  rw [hReserve,hmid,hhi] at hUp
  have hLow:= (abs_le.mp (hM α b x hα hαb.le hx hxα)).1
  change - (C/(α*Real.log x)+C/(b*Real.log x))≤
    (∑ p∈primeListInterval (x^α) (x^b),(p:ℝ)⁻¹)-d at hLow
  have hDrop:=hD P hlo hmid hhi hRatio hTh hDim
  unfold primeBinReciprocal at hUp hDrop hR
  simp only [one_div] at hUp hDrop hR
  linarith [hUp,hLow,hDrop,hR,hE]

end Erdos1189
