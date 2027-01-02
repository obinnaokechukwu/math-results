module
public import Erdos1189.AreaPrimeConcat
public import Erdos1189.AreaPrefixRectangles
public import Erdos1189.AreaTerminalPair
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Erdos1189
open Finset

noncomputable def areaPrefixPrimes (U:Finset AreaSegment) : Fin U.card→ℕ :=
  fun i=>(areaPrefixOrder U i).val.val.1

/-- The literal binary startup, ternary startup, greedy prime sequence,
then pure binary padding. A separate final binary terminal is supplied
by prime_order_area_count. -/
noncomputable def areaStartupSequence (b:ℕ) (U:Finset AreaSegment) (r:ℕ) :
    Fin (b+(b+(U.card+r)))→ℕ :=
  primeConcat (fun _:Fin b=>2) (primeConcat (fun _:Fin b=>3)
    (primeConcat (areaPrefixPrimes U) (fun _:Fin r=>2)))

def areaStartupGreedyIndex {b r:ℕ} {U:Finset AreaSegment} (i:Fin U.card) :
    Fin (b+(b+(U.card+r))) :=
  Fin.natAdd b (Fin.natAdd b (Fin.castAdd r i))

theorem areaStartupSequence_prime (b:ℕ) (U:Finset AreaSegment) (r:ℕ) :
    ∀ i,(areaStartupSequence b U r i).Prime := by
  unfold areaStartupSequence
  apply primeConcat_prime _ _ (fun _=>Nat.prime_two)
  apply primeConcat_prime _ _ (fun _=>Nat.prime_three)
  apply primeConcat_prime
  · intro i
    exact (areaPrefixOrder U i).val.property.1
  · exact fun _=>Nat.prime_two

theorem areaStartupSequence_odd {b:ℕ} (hb:0<b) (U:Finset AreaSegment) (r:ℕ) :
    ∃ i,areaStartupSequence b U r i≠2 := by
  refine ⟨Fin.natAdd b (Fin.castAdd (U.card+r) (⟨0,hb⟩:Fin b)),?_⟩
  simp only [areaStartupSequence,primeConcat,Fin.addCases_right,Fin.addCases_left]
  decide

theorem areaStartupGreedy_prime {b r:ℕ} {U:Finset AreaSegment} (i:Fin U.card) :
    areaStartupSequence b U r (areaStartupGreedyIndex i)=areaPrefixPrimes U i := by
  simp [areaStartupSequence,areaStartupGreedyIndex,primeConcat]

theorem areaStartupGreedy_count {b r:ℕ} {U:Finset AreaSegment} (i:Fin U.card) (p:ℕ) :
    primeOrderCount (areaStartupSequence b U r) (areaStartupGreedyIndex (b:=b) (r:=r) i).val p =
      (if 2=p then b else 0)+(if 3=p then b else 0)+primeOrderCount (areaPrefixPrimes U) i.val p := by
  unfold areaStartupSequence areaStartupGreedyIndex
  simp only [Fin.val_natAdd,Fin.val_castAdd,primeOrderCount_concat,Nat.add_sub_cancel_left]
  rw [primeOrderCount_full_const b _ p 2 (by omega),
    primeOrderCount_full_const b _ p 3 (by omega)]
  have hsub:i.val-U.card=0:=Nat.sub_eq_zero_of_le i.isLt.le
  rw [hsub,primeOrderCount_eq_zero_prefix,add_zero]
  omega

theorem areaStartupSequence_cost (b:ℕ) (U:Finset AreaSegment) (r:ℕ) :
    (∑ i:Fin (b+(b+(U.card+r))),(areaStartupSequence b U r i-1))=
      3*b+(∑ i:Fin U.card,(areaPrefixPrimes U i-1))+r := by
  unfold areaStartupSequence
  simp only [primeConcat_cost,show 2-1=1 by decide,show 3-1=2 by decide,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  change b+(b*2+((∑ i:Fin U.card,(areaPrefixPrimes U i-1))+r)) =
    3*b+(∑ i:Fin U.card,(areaPrefixPrimes U i-1))+r
  omega

theorem areaPrefixSlice_full (U:Finset AreaSegment) : areaPrefixSlice U U.card=U := by
  ext q
  rw [areaPrefixSlice_mem]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (areaPrefixOrder U i).property
  · intro h
    obtain ⟨i,hi⟩:=areaPrefixOrder_complete U h
    exact ⟨i,i.isLt,hi⟩

theorem areaPrefixCost_full (U:Finset AreaSegment) :
    areaPrefixCost U U.card=(∑ i:Fin U.card,(areaPrefixPrimes U i-1):ℕ) := by
  unfold areaPrefixCost
  rw [areaPrefixSlice_full,Nat.cast_sum]
  have hEq:∀ i:Fin U.card,areaSegmentCost (areaPrefixOrder U i).val=(areaPrefixPrimes U i-1:ℕ) := by
    intro i
    have h5:5≤areaPrefixPrimes U i:=(areaPrefixOrder U i).val.property.2.1
    change (areaPrefixPrimes U i:ℝ)-1=((areaPrefixPrimes U i-1:ℕ):ℝ)
    rw [Nat.cast_sub (show 1≤areaPrefixPrimes U i by omega),Nat.cast_one]
  rw [←Finset.sum_attach U (fun q=>areaSegmentCost q),←Finset.univ_eq_attach U]
  exact Fintype.sum_equiv (areaPrefixOrder U).symm _ _ (fun x=>by
    rw [←hEq]
    simp)

end Erdos1189
