module
public import Erdos1189.PrimeBinRounding
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

/-- Original small/large range endpoints, geometric ratio, exact
reserved primes, discard threshold and codeword dimension. -/
structure PrimeBinParameters where
  lo : ℝ
  mid : ℝ
  hi : ℝ
  β : ℝ
  reserve : Finset ℕ
  threshold : ℕ
  h : ℕ
  lo_pos : 0<lo
  lo_mid : lo≤mid
  mid_hi : mid≤hi
  ratio_gt : 1<β
  threshold_pos : 0<threshold
  h_pos : 0<h

abbrev RawPrimeBin (P:PrimeBinParameters) :=
  Fin (geometricBinCount P.lo P.mid P.β) ⊕ Fin (geometricBinCount P.mid P.hi P.β)

noncomputable def rawPrimeBin (P:PrimeBinParameters) : RawPrimeBin P→Finset ℕ
  | .inl j=>geometricBinPrimes P.lo P.mid P.β P.reserve j.val
  | .inr j=>geometricBinPrimes P.mid P.hi P.β P.reserve j.val

noncomputable def rawPrimeBinEnd (P:PrimeBinParameters) : RawPrimeBin P→ℕ
  | .inl j=>geometricBinEnd P.lo P.mid P.β j.val
  | .inr j=>geometricBinEnd P.mid P.hi P.β j.val

abbrev RetainedPrimeBin (P:PrimeBinParameters) := {a:RawPrimeBin P // P.threshold≤(rawPrimeBin P a).card}

noncomputable def retainedPrimeSet (P:PrimeBinParameters) (a:RetainedPrimeBin P) : Finset ℕ :=
  roundedBin P.h P.h_pos (rawPrimeBin P a.val)

noncomputable def retainedPrimeLevel (P:PrimeBinParameters) (a:RetainedPrimeBin P) : ℕ :=
  binLevel P.h (rawPrimeBin P a.val).card

abbrev RetainedPrimeCode (P:PrimeBinParameters) (a:RetainedPrimeBin P) :=
  Fin P.h→Fin (retainedPrimeLevel P a)

noncomputable def retainedPrimeLabel (P:PrimeBinParameters) (a:RetainedPrimeBin P)
    (q:RetainedPrimeCode P a) : ℕ := (roundedBinCodeEquiv P.h P.h_pos (rawPrimeBin P a.val) q).val

theorem rawPrimeBin_prime_range (P:PrimeBinParameters) (a:RawPrimeBin P) {p:ℕ}
    (hp:p∈rawPrimeBin P a) : p.Prime ∧ p∉P.reserve ∧ P.lo<(p:ℝ) ∧ (p:ℝ)≤P.hi := by
  rcases a with j|j
  · have h:= (geometricBinPrimes_spec P.lo P.mid P.β P.reserve j.val p P.lo_pos P.lo_mid P.ratio_gt).mp hp
    have hP:P.lo≤P.lo*P.β^j.val:=by
      have hh:1≤P.β^j.val:=one_le_pow₀ P.ratio_gt.le
      simpa using mul_le_mul_of_nonneg_left hh P.lo_pos.le
    exact ⟨h.1,h.2.1,hP.trans_lt h.2.2.1,h.2.2.2.1.trans P.mid_hi⟩
  · have h:= (geometricBinPrimes_spec P.mid P.hi P.β P.reserve j.val p
      (P.lo_pos.trans_le P.lo_mid) P.mid_hi P.ratio_gt).mp hp
    have hP:P.mid≤P.mid*P.β^j.val:=by
      have hh:1≤P.β^j.val:=one_le_pow₀ P.ratio_gt.le
      simpa using mul_le_mul_of_nonneg_left hh (P.lo_pos.le.trans P.lo_mid)
    exact ⟨h.1,h.2.1,P.lo_mid.trans_lt (hP.trans_lt h.2.2.1),h.2.2.2.1⟩

theorem rawPrimeBin_end (P:PrimeBinParameters) (a:RawPrimeBin P) {p:ℕ} (hp:p∈rawPrimeBin P a) :
    p≤rawPrimeBinEnd P a ∧ (rawPrimeBinEnd P a:ℝ)≤P.β*(p:ℝ) := by
  rcases a with j|j
  · exact geometricBin_endpoint_ratio P.lo P.mid P.β P.reserve j.val p P.lo_pos P.lo_mid P.ratio_gt hp
  · exact geometricBin_endpoint_ratio P.mid P.hi P.β P.reserve j.val p
      (P.lo_pos.trans_le P.lo_mid) P.mid_hi P.ratio_gt hp

theorem rawPrimeBin_end_le (P:PrimeBinParameters) (a:RawPrimeBin P) : (rawPrimeBinEnd P a:ℝ)≤P.hi := by
  have hlo:=P.lo_pos
  have hm:=P.lo_pos.trans_le P.lo_mid
  have hb:0<P.β:=by linarith [P.ratio_gt]
  rcases a with j|j
  · unfold rawPrimeBinEnd geometricBinEnd
    exact (Nat.floor_le (show 0≤min P.mid (P.lo*P.β^(j.val+1)) by
      exact le_min (P.lo_pos.le.trans P.lo_mid) (by positivity))).trans ((min_le_left _ _).trans P.mid_hi)
  · unfold rawPrimeBinEnd geometricBinEnd
    exact (Nat.floor_le (show 0≤min P.hi (P.mid*P.β^(j.val+1)) by
      exact le_min (P.lo_pos.le.trans (P.lo_mid.trans P.mid_hi)) (by positivity))).trans (min_le_left _ _)

theorem rawPrimeBin_disjoint (P:PrimeBinParameters) {a b:RawPrimeBin P} (hne:a≠b) :
    Disjoint (rawPrimeBin P a) (rawPrimeBin P b) := by
  rcases a with i|i <;> rcases b with j|j
  · exact geometricBin_disjoint P.lo P.mid P.β P.reserve P.lo_pos P.lo_mid P.ratio_gt
      (fun h=>hne (congrArg Sum.inl (Fin.ext h)))
  · apply disjoint_left.mpr
    intro p hp hq
    have h1:=(geometricBinPrimes_spec P.lo P.mid P.β P.reserve i.val p P.lo_pos P.lo_mid P.ratio_gt).mp hp
    have h2:=(geometricBinPrimes_spec P.mid P.hi P.β P.reserve j.val p
      (P.lo_pos.trans_le P.lo_mid) P.mid_hi P.ratio_gt).mp hq
    have hP:P.mid≤P.mid*P.β^j.val:=by
      simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ P.ratio_gt.le (n:=j.val)) (P.lo_pos.le.trans P.lo_mid)
    exact (not_lt_of_ge h1.2.2.2.1) (hP.trans_lt h2.2.2.1)
  · apply disjoint_left.mpr
    intro p hp hq
    have h1:=(geometricBinPrimes_spec P.mid P.hi P.β P.reserve i.val p
      (P.lo_pos.trans_le P.lo_mid) P.mid_hi P.ratio_gt).mp hp
    have h2:=(geometricBinPrimes_spec P.lo P.mid P.β P.reserve j.val p P.lo_pos P.lo_mid P.ratio_gt).mp hq
    have hP:P.mid≤P.mid*P.β^i.val:=by
      simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ P.ratio_gt.le (n:=i.val)) (P.lo_pos.le.trans P.lo_mid)
    exact (not_lt_of_ge h2.2.2.2.1) (hP.trans_lt h1.2.2.1)
  · exact geometricBin_disjoint P.mid P.hi P.β P.reserve (P.lo_pos.trans_le P.lo_mid) P.mid_hi P.ratio_gt
      (fun h=>hne (congrArg Sum.inr (Fin.ext h)))

theorem rawPrimeBin_cover (P:PrimeBinParameters) {p:ℕ} (hp:p.Prime) (hR:p∉P.reserve)
    (hlo:P.lo<(p:ℝ)) (hhi:(p:ℝ)≤P.hi) : ∃ a:RawPrimeBin P,p∈rawPrimeBin P a := by
  by_cases hmid:(p:ℝ)≤P.mid
  · obtain ⟨j,hj,hmem⟩:=geometricBin_cover P.lo P.mid P.β P.reserve p P.lo_pos P.lo_mid P.ratio_gt hp hR hlo hmid
    exact ⟨Sum.inl ⟨j,hj⟩,hmem⟩
  · obtain ⟨j,hj,hmem⟩:=geometricBin_cover P.mid P.hi P.β P.reserve p
      (P.lo_pos.trans_le P.lo_mid) P.mid_hi P.ratio_gt hp hR (lt_of_not_ge hmid) hhi
    exact ⟨Sum.inr ⟨j,hj⟩,hmem⟩

theorem retainedPrimeLevel_pos (P:PrimeBinParameters) (a:RetainedPrimeBin P) :0<retainedPrimeLevel P a:=
  binLevel_pos P.h _ P.h_pos (P.threshold_pos.trans_le a.property)

theorem retainedPrimeLabel_mem (P:PrimeBinParameters) (a:RetainedPrimeBin P) (q:RetainedPrimeCode P a) :
    retainedPrimeLabel P a q∈retainedPrimeSet P a:=
  (roundedBinCodeEquiv P.h P.h_pos (rawPrimeBin P a.val) q).property

theorem retainedPrimeLabel_surj (P:PrimeBinParameters) (a:RetainedPrimeBin P) {p:ℕ} (hp:p∈retainedPrimeSet P a) :
    ∃ q:RetainedPrimeCode P a,retainedPrimeLabel P a q=p:=by
  obtain ⟨q,hq⟩:=(roundedBinCodeEquiv P.h P.h_pos (rawPrimeBin P a.val)).surjective ⟨p,hp⟩
  exact ⟨q,congrArg Subtype.val hq⟩

theorem retainedPrimeLabel_inj (P:PrimeBinParameters) : Function.Injective
    (fun e:Σ a:RetainedPrimeBin P,RetainedPrimeCode P a=>retainedPrimeLabel P e.1 e.2) := by
  rintro ⟨a,q⟩ ⟨b,r⟩ he
  change retainedPrimeLabel P a q=retainedPrimeLabel P b r at he
  have ha:retainedPrimeLabel P a q∈rawPrimeBin P a.val:=
    roundedBin_subset _ _ _ (retainedPrimeLabel_mem P a q)
  have hb:retainedPrimeLabel P a q∈rawPrimeBin P b.val:=by rw [he];exact roundedBin_subset _ _ _ (retainedPrimeLabel_mem P b r)
  have hab:a=b:=by
    by_contra hn
    exact disjoint_left.mp (rawPrimeBin_disjoint P (fun h=>hn (Subtype.ext h))) ha hb
  subst b
  have hqr:q=r:=(roundedBinCodeEquiv P.h P.h_pos (rawPrimeBin P a.val)).injective (Subtype.ext he)
  subst r;rfl

theorem retainedPrimeCard (P:PrimeBinParameters) (a:RetainedPrimeBin P) :
    Fintype.card (RetainedPrimeCode P a)=(retainedPrimeLevel P a)^P.h := by simp [RetainedPrimeCode]

/-- Literal retained large-bin roster, in the order of the geometric
intervals (so no arbitrary enumeration of physical labels). -/
noncomputable def retainedLargeIndex (P:PrimeBinParameters) : Finset (Fin (geometricBinCount P.mid P.hi P.β)) :=
  univ.filter fun j=>P.threshold≤(rawPrimeBin P (.inr j)).card

noncomputable def retainedLargeEmbedding (P:PrimeBinParameters) :
    Fin (retainedLargeIndex P).card↪RetainedPrimeBin P :=
  ⟨fun j=>⟨Sum.inr ((retainedLargeIndex P).orderIsoOfFin rfl j).val,
    (mem_filter.mp ((retainedLargeIndex P).orderIsoOfFin rfl j).property).2⟩,
    by intro i j h;apply ((retainedLargeIndex P).orderIsoOfFin rfl).injective
       apply Subtype.ext
       exact Sum.inr.inj (congrArg Subtype.val h)⟩

end Erdos1189
