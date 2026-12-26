module
public import SharpSparseBases.AlgorithmPivotCandidate
import Mathlib.Tactic

/-! Exact finite rational pivot cost/coverage bounds for the physical
column stream. No probabilistic oracle or exponential enumeration. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C : ℕ} {Z : Fin d→Type} [∀ i,DecidableEq (Z i)]

theorem pivot_miss_pow (p w : ℚ) (marks : Fin N→Finset (Fin C)) (ys : List (Fin N)) (a : Fin C) :
    missProb p (ys.map fun y=>(w,marks y)) a=(1-p)^(ys.filter fun y=>a∈marks y).length := by
  induction ys with
  | nil=>simp [missProb]
  | cons y ys ih=>
    by_cases h:a∈marks y
    · simp [missProb,h,pow_succ] at ih ⊢
      rw [ih]
      ring
    · simpa [missProb,h] using ih

theorem pow_miss_lower (s j : ℕ) (hs:0<s) (hj:j≤s) :
    (j:ℚ)/(2*s)≤1-(1-1/(s:ℚ))^j := by
  let p:ℚ:=1/s
  have hs' : 0<(s:ℚ) := by exact_mod_cast hs
  have hp : 0≤p := by unfold p; positivity
  have hp1 : p≤1 := by unfold p; exact (div_le_one hs').mpr (by exact_mod_cast hs)
  have hpow : ∀ k:ℕ,(1-p)^k*(1+(k:ℚ)*p)≤1 := by
    intro k
    induction k with
    | zero=>norm_num
    | succ k ih=>
      rw [pow_succ,Nat.cast_succ]
      have he : (1-p)*(1+((k:ℚ)+1)*p)≤1+(k:ℚ)*p := by
        nlinarith only [mul_nonneg (by positivity : 0≤(k:ℚ)+1) (sq_nonneg p)]
      exact (calc
        (1-p)^k*(1-p)*(1+((k:ℚ)+1)*p) = (1-p)^k*((1-p)*(1+((k:ℚ)+1)*p)) := by ring
        _ ≤ (1-p)^k*(1+(k:ℚ)*p) := mul_le_mul_of_nonneg_left he (pow_nonneg (sub_nonneg.mpr hp1) _)
        _ ≤ 1 := ih)
  have hx : 0≤(j:ℚ)*p := by positivity
  have hx1 : (j:ℚ)*p≤1 := by
    unfold p
    rw [mul_one_div,div_le_one hs']
    exact_mod_cast hj
  have hh := hpow j
  have hq : (1-p)^j≤1/(1+(j:ℚ)*p) := (le_div_iff₀ (by positivity)).mpr hh
  have hc : 1/(1+(j:ℚ)*p)≤1-(j:ℚ)*p/2 := by
    apply (div_le_iff₀ (by positivity : 0<1+(j:ℚ)*p)).mpr
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx1)]
  have he : (j:ℚ)/(2*s)=(j:ℚ)*p/2 := by unfold p; ring
  rw [he]
  change (j:ℚ)*p/2≤1-(1-p)^j
  linarith [hq.trans hc]

def pivotMarkedFilter (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (z:GridTuple Z)
    (rows : Finset (Fin R)) (P:Finset (Fin N)) (c:Fin C) : Finset (Fin N) :=
  P.filter fun y=>c∈pivotColumnMarks E z rows y

theorem markedFilter_card (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (z:GridTuple Z)
    (rows : Finset (Fin R)) (P:Finset (Fin N)) (c:Fin C) :
    (pivotMarkedFilter E z rows P c).card=(weightedPivotMarks E z rows P c).card := by
  classical
  have he : (weightedPivotMarks E z rows P c).image Subtype.val=pivotMarkedFilter E z rows P c := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
      have hp : ∃ r∈rows,(r,z,x.val)∈E c := by
        simpa only [weightedPivotMarks,Finset.mem_filter,Finset.mem_univ,true_and] using hx
      exact Finset.mem_filter.mpr ⟨x.property,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        obtain ⟨r,hr,he⟩:=hp
        exact ⟨r,Finset.mem_filter.mpr ⟨hr,he⟩⟩⟩⟩
    · intro hy
      obtain ⟨hP,hm⟩:=Finset.mem_filter.mp hy
      obtain ⟨x,hx⟩:=(Finset.mem_filter.mp hm).2
      refine Finset.mem_image.mpr ⟨⟨y,hP⟩,?_,rfl⟩
      simp only [weightedPivotMarks,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  rw [←he,Finset.card_image_of_injective _ Subtype.val_injective]

theorem pivotCoverage_lower (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (hL:PartialGridLatin E)
    (z:GridTuple Z) (rows : Finset (Fin R)) (P:Finset (Fin N)) (s:ℕ) (hs:0<s)
    (hrows:rows.card=s) (W:ℚ) :
    (∑ c:Fin C,((pivotMarkedFilter E z rows P c).card:ℚ))/(2*s)≤
      pivotCoverage (1/(s:ℚ)) ∅ ((P.sort (·≤·)).map fun y=>(W,pivotColumnMarks E z rows y)) := by
  unfold pivotCoverage
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro c _
  simp only [Finset.notMem_empty,ite_false,pivot_miss_pow]
  have hh : ((P.sort (·≤·)).filter fun y=>c∈pivotColumnMarks E z rows y).length=
      (pivotMarkedFilter E z rows P c).card := by
    rw [←List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).filter _)]
    congr 1
    ext y
    simp [pivotMarkedFilter]
  rw [hh]
  apply pow_miss_lower s _ hs
  rw [markedFilter_card,←hrows]
  exact weightedPivotMarks_card_le hL z rows P c

end SharpSparseBases.Algorithm
