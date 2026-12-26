module
public import SharpSparseBases.AlgorithmFrameWidth
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm

/-- A rational value has a physical signed integer numerator and positive
denominator within the indicated binary width (no gcd computation required). -/
def RationalFits (w:ℕ) (q:ℚ):Prop := ∃ x:Fraction,x.value=q ∧ x.Fits w

theorem RationalFits_mono {u v:ℕ} {q:ℚ} (h:u≤v) (hq:RationalFits u q):RationalFits v q:=by
  obtain ⟨x,hx,hf⟩:=hq
  exact ⟨x,hx,hf.1.trans (Nat.pow_le_pow_right (by decide) h),hf.2.trans (Nat.pow_le_pow_right (by decide) h)⟩

theorem Fraction.mul_fits {u v:ℕ} {x y:Fraction} (hx:x.Fits u) (hy:y.Fits v):
    (x.mul y).Fits (u+v) := by
  unfold Fraction.Fits Fraction.mul at *
  rw [pow_add,Int.natAbs_mul]
  exact ⟨Nat.mul_le_mul hx.1 hy.1,Nat.mul_le_mul hx.2 hy.2⟩

theorem RationalFits_mul {u v:ℕ} {x y:ℚ} (hx:RationalFits u x) (hy:RationalFits v y):
    RationalFits (u+v) (x*y):=by
  obtain ⟨f,hf,hfw⟩:=hx
  obtain ⟨g,hg,hgw⟩:=hy
  exact ⟨f.mul g,by rw [Fraction.value_mul,hf,hg],Fraction.mul_fits hfw hgw⟩

theorem RationalFits_neg {w:ℕ} {q:ℚ} (h:RationalFits w q):RationalFits w (-q):=by
  obtain ⟨x,hx,hf⟩:=h
  exact ⟨x.neg,by rw [Fraction.value_neg,hx],by simpa [Fraction.Fits,Fraction.neg] using hf⟩

theorem RationalFits_nat (n:ℕ):RationalFits n (n:ℚ):=by
  refine ⟨⟨(n:ℤ),1,by decide⟩,by simp [Fraction.value],?_⟩
  constructor
  · simpa using (Nat.le_succ n).trans (pow_two_ge_succ n)
  · exact Nat.one_le_pow _ _ (by decide)

theorem RationalFits_sum (xs:List ℚ) (w:ℕ) (h:∀x∈xs,RationalFits w x):
    RationalFits (xs.length*(w+1)) xs.sum := by
  induction xs with
  | nil=>exact ⟨Fraction.zero,by simp [Fraction.value,Fraction.zero],by simp [Fraction.Fits,Fraction.zero]⟩
  | cons x xs ih=>
    obtain ⟨f,hf,hfw⟩:=h x (by simp)
    obtain ⟨g,hg,hgw⟩:=ih (fun y hy=>h y (by simp [hy]))
    refine ⟨f.add g,by simp [Fraction.value_add,hf,hg],?_⟩
    have hh:=Fraction.add_fits hfw hgw
    rw [show (x::xs).length*(w+1)=w+xs.length*(w+1)+1 by simp [Nat.add_mul];omega]
    exact hh

theorem sampled_denominator_pos {α:Type} (f:α→Factor) (pre:List α) (supports:List (List α))
    (h:∀s∈supports,s≠[]) : 0<denominator (sampleOf f pre supports) := by
  rw [denominator_sampleOf]
  unfold sampleSize
  induction supports with
  | nil=>simp
  | cons s ss ih=>
    simp only [List.map_cons,List.prod_cons]
    exact Nat.mul_pos (List.length_pos_iff.mpr (h s (by simp))) (ih (fun z hz=>h z (by simp [hz])))

theorem evalCoefficient_rational_fits {α:Type} (t:CoefficientTerm α) (k b N:ℕ)
    (h:t.SmallShape k) (pre:List α) (supports:List (List α))
    (hsupport:∀s∈supports,s.length≤N) (hpos:∀s∈supports,s≠[])
    (hnum:pre.length+supports.length≤b) :
    RationalFits (b*(N+4)+1) (evalCoefficient t.factors t.caps t.query pre supports) := by
  let S:=sampleOf t.factors pre supports
  obtain ⟨hn,hd⟩:=sampled_coefficient_word t k b N h pre supports hsupport hnum
  have hp:=sampled_denominator_pos t.factors pre supports hpos
  refine ⟨⟨(conditionalNumerator S t.caps t.query:ℤ),denominator S,hp⟩,?_ ,?_⟩
  · simp [Fraction.value,evalCoefficient,conditionalCoefficient,S]
  · constructor
    · simpa using hn.le
    · exact hd.trans (Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_add];omega))

theorem evalScore_rational_fits {α:Type} (ts:List (CoefficientTerm α)) (k b N w:ℕ)
    (h:∀t∈ts,t.SmallShape k) (hm:∀t∈ts,RationalFits w t.multiplier)
    (pre:List α) (supports:List (List α))
    (hsupport:∀s∈supports,s.length≤N) (hpos:∀s∈supports,s≠[])
    (hnum:pre.length+supports.length≤b) :
    RationalFits (ts.length*(w+b*(N+4)+2)) (evalScore ts pre supports) := by
  unfold evalScore
  have hh:=RationalFits_sum (ts.map fun t=>t.multiplier*evalCoefficient t.factors t.caps t.query pre supports)
    (w+(b*(N+4)+1)) ?_
  · simpa [Nat.add_assoc] using hh
  · intro q hq
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hq
    exact RationalFits_mul (hm t ht) (evalCoefficient_rational_fits t k b N (h t ht) pre supports hsupport hpos hnum)

end SharpSparseBases.Algorithm
