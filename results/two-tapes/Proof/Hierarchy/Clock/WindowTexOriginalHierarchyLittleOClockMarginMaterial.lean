module
public import WindowTexOriginalHierarchyRealRateScalingMaterial
public import WindowTexActualEpochShiftedUpperLedger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.TrailingInput

/-- The ordinary eventual epsilon formulation of F(f(n))=o(g(n))
for nonnegative integer g. Real-log rate is exactly the manuscript
shifted rate, not an unshifted logarithm proxy. -/
def TexHierarchyRateLittleOMaterial (f g : Nat→Nat):Prop:=
  ∀ ε : ℝ,0<ε→∃ N : Nat,∀ n≥N,originalPaperRealRoundRate (f n:ℝ)≤ε*(g n:ℝ)

/-- The f=O(g) inclusion's exact asymptotic inequality, from the
manuscript's f(n)≥n and F(f(n))=o(g(n)). -/
theorem texHierarchyEventuallyIncludedRateMaterial (f g : Nat→Nat)
    (atLeastInput : ∀ n,n≤f n) (little : TexHierarchyRateLittleOMaterial f g):
    ∃ N : Nat,∀ n≥N,(f n:ℝ)≤3*(g n:ℝ) :=by
  obtain ⟨N,small⟩:=little 1 zero_lt_one
  refine ⟨max N 4,?_⟩
  intro n hn
  have large : 4≤f n:=(Nat.le_max_right N 4).trans (hn.trans (atLeastInput n))
  have low:=texEpochRealRateAbsorbsEarly (f n) large
  have high:=small n ((Nat.le_max_left N 4).trans hn)
  linarith

/-- Exact eventual margin for the fixed description's O_e(n+1)
setup and O_e(F(c f(n))) interpretation. For every fixed positive
scale c≥1 and nonnegative constants A,B, the manuscript little-o
premise leaves a strict primitive clock margin for every sufficiently
long input. This is independent of any assumed interpreter existence. -/
theorem texHierarchyEventuallyPrimitiveClockMarginMaterial (f g : Nat→Nat)
    (atLeastInput : ∀ n,n≤f n) (clockAtLeastInput : ∀ n,n≤g n)
    (little : TexHierarchyRateLittleOMaterial f g)
    (c A B : ℝ) (cOne : 1≤c) (aNonneg : 0≤A) (bNonneg : 0≤B):
    ∃ N : Nat,∀ n≥N,A*((n:ℝ)+1)+B*originalPaperRealRoundRate (c*(f n:ℝ))<(g n:ℝ) :=by
  let D:=6*A+B*(c*(1+originalPaperRealBaseTwoLog c))
  have lc : 0≤originalPaperRealBaseTwoLog c:=original_paper_base_two_log_nonneg cOne
  have coef : 0≤c*(1+originalPaperRealBaseTwoLog c):=mul_nonneg (by linarith) (by linarith)
  have dNonneg : 0≤D:=add_nonneg (mul_nonneg (by linarith) aNonneg) (mul_nonneg bNonneg coef)
  let ε:=1/(D+1)
  have dPos : 0<D+1:=by linarith
  have epsPos : 0<ε:=one_div_pos.mpr dPos
  have productLt : D*ε<1:=by
    dsimp [ε]
    rw [mul_one_div]
    exact (div_lt_one dPos).mpr (by linarith)
  obtain ⟨N,small⟩:=little ε epsPos
  refine ⟨max N 4,?_⟩
  intro n hn
  have nLarge : 4≤n:=(Nat.le_max_right N 4).trans hn
  have fLarge : 4≤f n:=nLarge.trans (atLeastInput n)
  have fOne : (1:ℝ)≤(f n:ℝ):=by
    simpa only [Nat.cast_one] using (Nat.cast_le.mpr (show 1≤f n by omega) : ((1:Nat):ℝ)≤(f n:ℝ))
  have nLe : (n:ℝ)≤(f n:ℝ):=Nat.cast_le.mpr (atLeastInput n)
  have gPos : (0:ℝ)<(g n:ℝ):=Nat.cast_pos.mpr (by have hg:=clockAtLeastInput n;omega)
  have fRate:=texEpochRealRateAbsorbsEarly (f n) fLarge
  have nRate : (n:ℝ)+1≤6*originalPaperRealRoundRate (f n:ℝ):=by linarith
  have scale:=texHierarchyFixedMultiplicativeRealRateMaterial c (f n:ℝ) cOne fOne
  have bound:=small n ((Nat.le_max_left N 4).trans hn)
  calc
    _≤A*(6*originalPaperRealRoundRate (f n:ℝ))+
      B*((c*(1+originalPaperRealBaseTwoLog c))*originalPaperRealRoundRate (f n:ℝ)):=
      add_le_add (mul_le_mul_of_nonneg_left nRate aNonneg) (mul_le_mul_of_nonneg_left scale bNonneg)
    _=D*originalPaperRealRoundRate (f n:ℝ):=by dsimp [D];ring
    _≤D*(ε*(g n:ℝ)):=mul_le_mul_of_nonneg_left bound dNonneg
    _=(D*ε)*(g n:ℝ):=by ring
    _<1*(g n:ℝ):=mul_lt_mul_of_pos_right productLt gPos
    _=_:=one_mul _

end TwoTapes.TrailingInput
