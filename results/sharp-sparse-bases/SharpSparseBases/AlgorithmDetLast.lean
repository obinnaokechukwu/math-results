module
public import SharpSparseBases.AlgorithmPadding
public import SharpSparseBases.WeightedFiniteGreedy
import all SharpSparseBases.AlgorithmWeightedChoice
import all SharpSparseBases.AlgorithmWeightedOutcome
import all SharpSparseBases.WeightedGreedy
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
open WeightedMarked WeightedGreedy

set_option maxHeartbeats 1200000 in
/-- The same quantitative marked moment and signed first-moment bound applies
to the actual deterministic output, with inactive rows and marks represented
by empty relations. The exact rational threshold is used by the algorithm. -/
theorem deterministic_last_score {R C N b k g ell T:ℕ}
    (hN:0<N) (hk:2≤k) (hkb:k≤b) (hT:0<T) (hg:0<g) (hell:0<ell)
    (rowsLive:Finset (Fin R)) (marksLive:Finset (Fin C))
    (hR:0<rowsLive.card) (hC:0<marksLive.card)
    (I:Fin R→Finset (Fin N)) (M:Fin R→Fin N→Finset (Fin C))
    (hcard:∀x∈rowsLive,(I x).card=T) (hout:∀x,x∉rowsLive→I x=∅)
    (hmark:∀x y,M x y⊆marksLive)
    (hm:∀x y,y∈I x→g≤(M x y).card ∧ (M x y).card≤2*g)
    (hdeg:∀x c,(markColumns (I x) (M x) c).card≤ell)
    (ε:ℚ) (hε0:0<ε) (hε1:ε<1)
    (hpen:(k.choose 2:ℝ)*(2*g*ell:ℕ)/T≤1/2)
    (hmoment:∀c:↥marksLive,
      average (fun Y:WeightedMarked.Sample N b=>(WeightedGreedy.Z k
        (fun x:↥rowsLive=>I x.val) (fun x y=>restrictMarkset (M x.val y) marksLive) Y c)^2)≤
        2*((rowsLive.card:ℝ)*nuStar N b k T ell)^2) :
    0<Jmean b g k I M ∧ 0<Kmean b k I M ∧
    ∃ Y rows,weightedOutcome hN ε b g k I M=some (Y,rows) ∧
      let U := coveredRows (fun x=>rowCover (I x) (M x) Y) rows
      0<U.card ∧ (rows.card:ℝ)*((1-(ε:ℝ))*(g:ℝ)*k)≤U.card ∧
      (ε:ℝ)^2*((g:ℝ)*T/ell)^2/(8*(marksLive.card:ℝ))≤U.card := by
  classical
  let I' : ↥rowsLive→Finset (Fin N) := fun x=>I x.val
  let M' : ↥rowsLive→Fin N→Finset ↥marksLive := fun x y=>restrictMarkset (M x.val y) marksLive
  let μ := (rowsLive.card:ℝ)*nuStar N b k T ell
  have hν : 0<nuStar N b k T ell := by unfold nuStar;have hh := Nat.choose_pos hkb;positivity
  have hμ : 0<μ := by unfold μ;positivity
  have hMcard : ∀x:↥rowsLive,∀y∈I' x,g≤(M' x y).card ∧ (M' x y).card≤2*g := by
    intro x y hy
    unfold M'
    rw [restrictMarkset_card _ _ (hmark _ _)]
    exact hm x.val y hy
  have hMdeg : ∀x:↥rowsLive,∀c:↥marksLive,(markColumns (I' x) (M' x) c).card≤ell := by
    intro x c
    unfold I' M'
    rw [markColumns_submark]
    exact hdeg x.val c.val
  have hJ (Y:WeightedMarked.Sample N b) :
      Jprime g k I M Y=Jprime g k I' M' Y := by
    rw [Jprime_subrows (by omega : 0<k) I M rowsLive hout]
    exact Jprime_submarks I' (fun x=>M x.val) marksLive (fun (x:↥rowsLive) y=>hmark x.val y) Y
  have hK (Y:WeightedMarked.Sample N b) :
      K k I M Y=K k I' M' Y := by
    rw [K_subrows I M rowsLive hout]
    exact K_submarks I' (fun x=>M x.val) marksLive (fun (x:↥rowsLive) y=>hmark x.val y) Y
  let A := average (fun Y:WeightedMarked.Sample N b=>Jprime g k I M Y)
  let B := average (fun Y:WeightedMarked.Sample N b=>K k I M Y)
  have hbase : (g:ℝ)*k*(Fintype.card ↥rowsLive:ℝ)*(b.choose k:ℝ)*((T:ℝ)/N)^k =
      (g:ℝ)*T/ell*μ := by
    rw [Fintype.card_coe]
    unfold μ nuStar
    have hks:k=k-1+1 := by omega
    conv_lhs => rw [hks,pow_succ]
    rw [Nat.sub_add_cancel (by omega:1≤k)]
    field_simp [show (N:ℝ)≠0 by positivity,show (ell:ℝ)≠0 by positivity]
  have hAlower : (g:ℝ)*T/ell*μ/2≤A := by
    have hh := Jprime_average_lower (b:=b) hN hk hT I' M' (fun x=>hcard x.val x.prop)
      (fun x y hy=>(hMcard x y hy).2) hMdeg
    rw [hbase] at hh
    have hh' : (g:ℝ)*T/ell*μ/2≤(g:ℝ)*T/ell*μ*(1-(k.choose 2:ℝ)*(2*g*ell:ℕ)/T) := by
      nlinarith [mul_nonneg (show 0≤(g:ℝ)*T/ell*μ by positivity)
        (show 0≤1/2-(k.choose 2:ℝ)*(2*g*ell:ℕ)/T by linarith)]
    unfold A
    simp_rw [hJ]
    exact hh'.trans hh
  have hA:0<A:=lt_of_lt_of_le (by positivity) hAlower
  have hB:0<B:=mean_K_positive hN (by omega) hg I M (fun x y hy=>(hm x y hy).1) hA
  have hBupper:B≤2*(marksLive.card:ℝ)*μ^2 := by
    unfold B
    simp_rw [hK]
    unfold K
    rw [average_sum]
    calc
      _ ≤ ∑ _c:↥marksLive,2*μ^2 := Finset.sum_le_sum fun c _=>hmoment c
      _ = _ := by simp;ring
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (show 0<(Jmean b g k I M:ℝ) by rw [Jmean_exact b g k I M]; exact hA)
  · exact_mod_cast (show 0<(Kmean b k I M:ℝ) by rw [Kmean_exact b k I M]; exact hB)
  obtain ⟨Y,rows,ho,hrows,hcov⟩ := weightedOutcome_correct hN ε hε0 hε1 b g k hg (by omega)
    I M (fun x y hy=>(hm x y hy).1) hA hB
  refine ⟨Y,rows,ho,?_,hrows,?_⟩
  · have hp : 0<(ε:ℝ)^2*A^2/B := by
      have hh : 0<(ε:ℝ):=by exact_mod_cast hε0
      positivity
    exact_mod_cast hp.trans_le hcov
  · refine le_trans ?_ hcov
    have hnum : (((g:ℝ)*T/ell*μ)/2)^2≤A^2 := pow_le_pow_left₀ (by positivity) hAlower 2
    calc
      _ = (ε:ℝ)^2*(((g:ℝ)*T/ell*μ)/2)^2/(2*(marksLive.card:ℝ)*μ^2) := by field_simp [hμ.ne'];ring
      _ ≤ (ε:ℝ)^2*(((g:ℝ)*T/ell*μ)/2)^2/B := div_le_div_of_nonneg_left (by positivity) hB hBupper
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (sq_nonneg _)) hB.le

end SharpSparseBases.Algorithm
