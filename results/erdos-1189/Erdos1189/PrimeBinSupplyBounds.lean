module
public import Erdos1189.PrimeBinLoss
public import Erdos1189.AreaPrimeBounds
public import Erdos1189.PrimeInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

theorem rawPrimeBin_count_bound (P:PrimeBinParameters) :
    (Fintype.card (RawPrimeBin P):ℝ)≤Real.log (P.hi/P.lo)/Real.log P.β+4 := by
  have h1:=geometricBinCount_upper P.lo P.mid P.β P.lo_pos P.lo_mid P.ratio_gt
  have h2:=geometricBinCount_upper P.mid P.hi P.β (P.lo_pos.trans_le P.lo_mid) P.mid_hi P.ratio_gt
  have hm:0<P.mid:=P.lo_pos.trans_le P.lo_mid
  have hh:0<P.hi:=hm.trans_le P.mid_hi
  rw [Real.log_div hm.ne' P.lo_pos.ne'] at h1
  rw [Real.log_div hh.ne' hm.ne'] at h2
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.cast_add,Real.log_div hh.ne' P.lo_pos.ne']
  rw [sub_div] at h1 h2 ⊢
  linarith

theorem retainedPrimeBin_card_le (P:PrimeBinParameters) :
    Fintype.card (RetainedPrimeBin P)≤Fintype.card (RawPrimeBin P) :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- Original unreserved raw bin mass is at most the literal Mertens
prime interval, since every prime lies in at most one bin. -/
theorem rawPrimeBin_mass_le (P:PrimeBinParameters) :
    (∑ a:RawPrimeBin P,primeBinReciprocal (rawPrimeBin P a))≤
      primeReciprocalHarmonic P.hi-primeReciprocalHarmonic P.lo := by
  classical
  let U:Finset ℕ:=univ.biUnion (rawPrimeBin P)
  let L:=Nat.primesLE ⌊P.lo⌋₊
  let H:=Nat.primesLE ⌊P.hi⌋₊
  have hSub:U⊆H\L:=by
    intro p hp
    obtain ⟨a,_,ha⟩:=mem_biUnion.mp hp
    have hh:=rawPrimeBin_prime_range P a ha
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hh.2.2.2,hh.1⟩,?_⟩
    intro h
    exact (not_le_of_gt hh.2.2.1) ((Nat.le_floor_iff P.lo_pos.le).mp (Nat.mem_primesLE.mp h).1)
  have hd:Set.PairwiseDisjoint (↑(univ:Finset (RawPrimeBin P))) (rawPrimeBin P):=
    fun a _ b _ hne=>rawPrimeBin_disjoint P hne
  have hE:primeBinReciprocal U=∑ a:RawPrimeBin P,primeBinReciprocal (rawPrimeBin P a):=by
    unfold U primeBinReciprocal
    rw [sum_biUnion hd]
  have hD:primeBinReciprocal (H\L)=primeReciprocalHarmonic P.hi-primeReciprocalHarmonic P.lo:=by
    change primeBinReciprocal (primeListInterval P.lo P.hi)=_
    simpa only [primeBinReciprocal,one_div] using primeListInterval_reciprocal (P.lo_mid.trans P.mid_hi)
  rw [←hE,←hD]
  exact primeBinReciprocal_mono hSub

/-- Uniform true prime-bin population bound needed for the code and
signed increment numerics. The PNT estimate is at each actual integer
endpoint, and the common lower cutoff gives log u≥δ log x. -/
theorem retainedPrimeBin_population_bound : ∃ C:ℝ,0≤C∧∀ (P:PrimeBinParameters) (x δ:ℝ),
    1<x→0<δ→5≤P.lo→x^δ≤P.lo→∀ a:RetainedPrimeBin P,
      (Fintype.card (RetainedPrimeCode P a):ℝ)≤(C/δ)/Real.log x*(rawPrimeBinEnd P a.val:ℝ) := by
  obtain ⟨C,hC,hPNT⟩:=primeCountStep_global_upper
  refine ⟨C,hC,?_⟩
  intro P x δ hx hδ hlo hCut a
  let B:=rawPrimeBin P a.val
  let y:=rawPrimeBinEnd P a.val
  have hRaw:B⊆Nat.primesLE y:=by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(rawPrimeBin_end P a.val hp).1,(rawPrimeBin_prime_range P a.val hp).1⟩
  have hn:0<B.card:=P.threshold_pos.trans_le a.property
  obtain ⟨p,hp⟩:=card_pos.mp hn
  have hyLo:P.lo≤(y:ℝ):=(rawPrimeBin_prime_range P a.val hp).2.2.1.le.trans
    (by exact_mod_cast (rawPrimeBin_end P a.val hp).1)
  have hy5:5≤(y:ℝ):=hlo.trans hyLo
  have hy:0<(y:ℝ):=by linarith
  have hlogx:0<Real.log x:=Real.log_pos hx
  have hlogy:0<Real.log (y:ℝ):=Real.log_pos (by linarith)
  have hR:δ*Real.log x≤Real.log (y:ℝ):=by
    have hh:=Real.log_le_log (Real.rpow_pos_of_pos (by linarith) δ) (hCut.trans hyLo)
    rw [Real.log_rpow (by linarith :0<x)] at hh
    exact hh
  have hPop:Fintype.card (RetainedPrimeCode P a)=(retainedPrimeSet P a).card:=by
    rw [retainedPrimeCard]
    exact (roundedBin_card _ _ _).symm
  have hC' : (Fintype.card (RetainedPrimeCode P a):ℝ)≤primeCountStep (y:ℝ):=by
    rw [hPop,primeCountStep,Nat.floor_natCast,←Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast (card_le_card (roundedBin_subset P.h P.h_pos B)).trans (card_le_card hRaw)
  have hNum:=hPNT (y:ℝ) hy5
  have he:C*((y:ℝ)/ (δ*Real.log x))=(C/δ)/Real.log x*(y:ℝ):=by ring
  calc
    _ ≤ _ := hC'.trans hNum
    _ ≤ C*((y:ℝ)/(δ*Real.log x)):=mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hy.le (mul_pos hδ hlogx) hR) hC
    _ = _:=he

end Erdos1189
