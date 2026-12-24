/- The literal Appendix B upper certificate and interval for the planar body. -/
module

public import TuranConvex.ActualPolarUpper
public import TuranConvex.ConcreteStar
public import TuranConvex.ExplicitLower
public import TuranConvex.FixedGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Real.Pi.Bounds
public import TuranConvex.PlanarUpperTangent
public import TuranConvex.PlanarUpperBranch
public import TuranConvex.PlanarUpperMomentEnclosures
import all TuranConvex.PlanarUpperMomentEnclosures
import all TuranConvex.PolarBallMoments
import all TuranConvex.Interface

public section
open MeasureTheory
open scoped Pointwise ENNReal

namespace TuranConvex

/- These are only the earlier, separate measured-input lemmas used in the
terminal calculation. Their true proof provider is wired into the final roots,
not presumed from the definition below. -/
private structure PlanarUpperEvidence : Prop where
  integrable (k m : ℕ) (hkm : m+1<k) :
    IntegrableOn (fun s : ℝ ↦ s^m/(planarStarSlopeSupport s)^k) (Set.Ioi (0:ℝ)) volume
  g : 3.788477955 < planarUpperMoment 2 0 ∧ planarUpperMoment 2 0 < 3.788477956
  v : 2.315038473 < planarUpperMoment 4 0 ∧ planarUpperMoment 4 0 < 2.315038474
  w : 9.370406363 < planarUpperMoment 4 2 ∧ planarUpperMoment 4 2 < 9.370406364
  a : 1.952645999 < planarUpperMoment 6 0 ∧ planarUpperMoment 6 0 < 1.952646000
  b : 3.743273726 < planarUpperMoment 6 2 ∧ planarUpperMoment 6 2 < 3.743273727
  c : 32.178731081 < planarUpperMoment 6 4 ∧ planarUpperMoment 6 4 < 32.178731082

private theorem positive_product_box {a b al au bl bu : ℝ}
    (hal : 0 ≤ al) (hbl : 0 ≤ bl) (ha : al<a ∧ a<au) (hb : bl<b ∧ b<bu) :
    al*bl<a*b ∧ a*b<au*bu := by
  have ha0 : 0<a := hal.trans_lt ha.1
  have hb0 : 0<b := hbl.trans_lt hb.1
  constructor
  · calc
      al*bl ≤ a*bl := mul_le_mul_of_nonneg_right ha.1.le hbl
      _ < a*b := mul_lt_mul_of_pos_left hb.1 ha0
  · calc
      a*b < au*b := mul_lt_mul_of_pos_right ha.2 hb0
      _ ≤ au*bu := mul_le_mul_of_nonneg_left hb.2.le (ha0.trans ha.2).le

private theorem div_between_positive_box {d n dL dU nL nU xL xU : ℝ}
    (hd : 0 < d) (hdb : dL<d ∧ d<dU) (hnb : nL<n ∧ n<nU)
    (hx0 : 0<xL) (hx1 : 0<xU)
    (hL : xL*dU<nL) (hU : nU<xU*dL) :
    xL<n/d ∧ n/d<xU := by
  constructor
  · exact (lt_div_iff₀ hd).2
      (((mul_lt_mul_of_pos_left hdb.2 hx0).trans hL).trans hnb.1)
  · exact (div_lt_iff₀ hd).2
      ((hnb.2.trans hU).trans (mul_lt_mul_of_pos_left hdb.1 hx1))

private theorem planar_fit_from_evidence (E : PlanarUpperEvidence) :
    0 < planarUpperDet ∧
    planarUpperMoment 6 0 * planarUpperFit0 + planarUpperMoment 6 2 * planarUpperFit1 =
      planarUpperMoment 4 0 ∧
    planarUpperMoment 6 2 * planarUpperFit0 + planarUpperMoment 6 4 * planarUpperFit1 =
      planarUpperMoment 4 2 ∧
    0.80740956 < planarUpperFit0 ∧ planarUpperFit0 < 0.80740958 ∧
    0.19727475 < planarUpperFit1 ∧ planarUpperFit1 < 0.19727477 := by
  let A := planarUpperMoment 6 0
  let B := planarUpperMoment 6 2
  let C := planarUpperMoment 6 4
  let v := planarUpperMoment 4 0
  let w := planarUpperMoment 4 2
  let D := A*C-B^2
  let n0 := C*v-B*w
  let n1 := A*w-B*v
  let dL : ℝ := 1.952645999*32.178731081 - 3.743273727^2
  let dU : ℝ := 1.952646000*32.178731082 - 3.743273726^2
  let pL : ℝ := 32.178731081*2.315038473 - 3.743273727*9.370406364
  let pU : ℝ := 32.178731082*2.315038474 - 3.743273726*9.370406363
  let qL : ℝ := 1.952645999*9.370406363 - 3.743273727*2.315038474
  let qU : ℝ := 1.952646000*9.370406364 - 3.743273726*2.315038473
  have hAC := positive_product_box (by norm_num) (by norm_num) E.a E.c
  have hBB := positive_product_box (by norm_num) (by norm_num) E.b E.b
  have hCv := positive_product_box (by norm_num) (by norm_num) E.c E.v
  have hBw := positive_product_box (by norm_num) (by norm_num) E.b E.w
  have hAw := positive_product_box (by norm_num) (by norm_num) E.a E.w
  have hBv := positive_product_box (by norm_num) (by norm_num) E.b E.v
  have hDB : dL < D ∧ D < dU := by
    constructor <;> dsimp only [dL,dU,D,A,B,C] <;> simp only [pow_two]
    · linarith only [hAC.1,hBB.2]
    · linarith only [hAC.2,hBB.1]
  have hpB : pL<n0 ∧ n0<pU := by
    constructor <;> dsimp only [pL,pU,n0,A,B,C,v,w]
    · linarith only [hCv.1,hBw.2]
    · linarith only [hCv.2,hBw.1]
  have hqB : qL<n1 ∧ n1<qU := by
    constructor <;> dsimp only [qL,qU,n1,A,B,C,v,w]
    · linarith only [hAw.1,hBv.2]
    · linarith only [hAw.2,hBv.1]
  have hD : 0<D := (show 0<dL by norm_num [dL]).trans hDB.1
  have h0 : (0.80740956:ℝ)<n0/D ∧ n0/D<0.80740958 :=
    div_between_positive_box hD hDB hpB (by norm_num) (by norm_num)
      (by norm_num [dU,pL]) (by norm_num [dL,pU])
  have h1 : (0.19727475:ℝ)<n1/D ∧ n1/D<0.19727477 :=
    div_between_positive_box hD hDB hqB (by norm_num) (by norm_num)
      (by norm_num [dU,qL]) (by norm_num [dL,qU])
  change 0<D ∧ A*(n0/D)+B*(n1/D)=v ∧ B*(n0/D)+C*(n1/D)=w ∧
    (0.80740956:ℝ)<n0/D ∧ n0/D<0.80740958 ∧ (0.19727475:ℝ)<n1/D ∧ n1/D<0.19727477
  refine ⟨hD, ?_, ?_, h0.1,h0.2,h1.1,h1.2⟩
  · field_simp [hD.ne']; dsimp only [n0,n1,D]; ring
  · field_simp [hD.ne']; dsimp only [n0,n1,D]; ring

private theorem planar_delta_from_evidence (E : PlanarUpperEvidence) (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody) :
    0.0560243 < polarDelta K ∧ polarDelta K < 0.0560246 := by
  have hb20 := E.integrable 2 0 (by decide)
  have hb40 := E.integrable 4 0 (by decide)
  have hb42 := E.integrable 4 2 (by decide)
  have hb60 := E.integrable 6 0 (by decide)
  have hb62 := E.integrable 6 2 (by decide)
  have hb64 := E.integrable 6 4 (by decide)
  obtain ⟨_,hn0,hn1,hx0l,hx0u,hx1l,hx1u⟩ := planar_fit_from_evidence E
  have branch := planarStar_quadratic_fit_branch planarUpperFit0 planarUpperFit1
    (le_of_lt ((by norm_num : (0.80740:ℝ) < 0.80740956).trans hx0l))
    (le_of_lt ((by norm_num : (0.19727:ℝ) < 0.19727475).trans hx1l))
  have eqDelta := planarStar_polarDelta_eq_actual_quadratic_fit K hK planarUpperFit0 planarUpperFit1
    (by simpa only [pow_zero,one_div] using hb20)
    (by simpa only [pow_zero,one_div] using hb40) hb42
    (by simpa only [pow_zero,one_div] using hb60) hb62 hb64 hn0 hn1 branch
  rw [eqDelta]
  let G := planarUpperMoment 2 0
  let V := planarUpperMoment 4 0
  let W := planarUpperMoment 4 2
  let T := V*planarUpperFit0+W*planarUpperFit1
  have hGp : 0<G := (by norm_num : (0:ℝ)<3.788477955).trans E.g.1
  have hV := positive_product_box (by norm_num) (by norm_num) E.v (And.intro hx0l hx0u)
  have hW := positive_product_box (by norm_num) (by norm_num) E.w (And.intro hx1l hx1u)
  have hTL : (2.315038473*0.80740956+9.370406363*0.19727475:ℝ)<T := add_lt_add hV.1 hW.1
  have hTU : T<(2.315038474*0.80740958+9.370406364*0.19727477:ℝ) := add_lt_add hV.2 hW.2
  have hR0 : T/G < 1-(0.0560243:ℝ)/3 := by
    apply (div_lt_iff₀ hGp).2
    calc
      T < (2.315038474*0.80740958+9.370406364*0.19727477:ℝ) := hTU
      _ < (1-(0.0560243:ℝ)/3)*3.788477955 := by norm_num
      _ < (1-(0.0560243:ℝ)/3)*G := mul_lt_mul_of_pos_left E.g.1 (by norm_num)
  have hR1 : 1-(0.0560246:ℝ)/3 < T/G := by
    apply (lt_div_iff₀ hGp).2
    calc
      (1-(0.0560246:ℝ)/3)*G < (1-(0.0560246:ℝ)/3)*3.788477956 :=
        mul_lt_mul_of_pos_left E.g.2 (by norm_num)
      _ < (2.315038473*0.80740956+9.370406363*0.19727475:ℝ) := by norm_num
      _ < T := hTL
  change (0.0560243:ℝ)<3*(1-T/G) ∧ 3*(1-T/G)<0.0560246
  constructor
  · linarith only [hR0]
  · linarith only [hR1]

private theorem planar_upper_from_evidence (E : PlanarUpperEvidence) :
    turanConstant ((2 : ℝ) • planarStarBody) / (volume planarStarBody).toReal < 1.02081 := by
  obtain ⟨K,hK⟩ := planarStarBody_symmetricBody
  let G := planarUpperMoment 2 0
  let δ := polarDelta K
  have hδ : (0.0560243:ℝ)<δ := (planar_delta_from_evidence E K hK).1
  have hG : (3.788477955:ℝ)<G := E.g.1
  have hGp : 0<G := (by norm_num : (0:ℝ)<3.788477955).trans hG
  have hDp : 0<(1+δ) := by linarith only [hδ]
  have hPV := (planarStar_polar_area_eq_slope_mass K hK).2
  have hT := (turan_polar_volume_bounds (by decide : 0<2) K).2
  change turanConstant ((2:ℝ) • (K.val : Set (Ambient 2))) ≤
    polarUnitBallVolume 2^2 / ((volume : Measure (Ambient 2)).real (euclideanPolarBody K) * (1+δ)) at hT
  rw [hK,polarUnitBallVolume_two_eq_pi,hPV] at hT
  change turanConstant ((2:ℝ) • planarStarBody) ≤ Real.pi^2/(2*G*(1+δ)) at hT
  rw [planarStarBody_volume_real, div_lt_iff₀ (by norm_num : (0:ℝ)<29/24)]
  apply hT.trans_lt
  apply (div_lt_iff₀ (show 0<2*G*(1+δ) by positivity)).2
  have hPi : Real.pi < (355/113:ℝ) := Real.pi_lt_d20.trans (by norm_num)
  have hPi2 : Real.pi^2<(355/113:ℝ)^2 :=
    pow_lt_pow_left₀ hPi Real.pi_pos.le (by decide)
  calc
    Real.pi^2 < (355/113:ℝ)^2 := hPi2
    _ < 1.02081*(29/24)*(2*3.788477955*(1+0.0560243)) := by norm_num
    _ < 1.02081*(29/24)*(2*G*(1+δ)) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      calc
        (2:ℝ)*3.788477955*(1+0.0560243) < 2*G*(1+0.0560243) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hG (by norm_num)) (by norm_num)
        _ < 2*G*(1+δ) := mul_lt_mul_of_pos_left (by linarith only [hδ]) (by positivity)

private theorem planar_measured_evidence : PlanarUpperEvidence := by
  refine ⟨planarUpper_moment_integrable,?_,?_,?_,?_,?_,?_⟩
  · have H := (planarUpper_moment_enclosures (0:Fin 6)).2
    change (3788477955:ℝ)/10^9 < planarUpperMoment 2 0 ∧
      planarUpperMoment 2 0 < ((3788477955:ℝ)+1)/10^9 at H
    norm_num at H ⊢
    exact H
  · have H := (planarUpper_moment_enclosures (1:Fin 6)).2
    change (2315038473:ℝ)/10^9 < planarUpperMoment 4 0 ∧
      planarUpperMoment 4 0 < ((2315038473:ℝ)+1)/10^9 at H
    norm_num at H ⊢
    exact H
  · have H := (planarUpper_moment_enclosures (2:Fin 6)).2
    change (9370406363:ℝ)/10^9 < planarUpperMoment 4 2 ∧
      planarUpperMoment 4 2 < ((9370406363:ℝ)+1)/10^9 at H
    norm_num at H ⊢
    exact H
  · have H := (planarUpper_moment_enclosures (3:Fin 6)).2
    change (1952645999:ℝ)/10^9 < planarUpperMoment 6 0 ∧
      planarUpperMoment 6 0 < ((1952645999:ℝ)+1)/10^9 at H
    norm_num at H ⊢
    exact H
  · have H := (planarUpper_moment_enclosures (4:Fin 6)).2
    change (3743273726:ℝ)/10^9 < planarUpperMoment 6 2 ∧
      planarUpperMoment 6 2 < ((3743273726:ℝ)+1)/10^9 at H
    norm_num at H ⊢
    exact H
  · have H := (planarUpper_moment_enclosures (5:Fin 6)).2
    change (32178731081:ℝ)/10^9 < planarUpperMoment 6 4 ∧
      planarUpperMoment 6 4 < ((32178731081:ℝ)+1)/10^9 at H
    norm_num at H ⊢
    exact H

theorem planarUpperFit_normal_and_enclosed :
    0 < planarUpperDet ∧
    planarUpperMoment 6 0 * planarUpperFit0 + planarUpperMoment 6 2 * planarUpperFit1 =
      planarUpperMoment 4 0 ∧
    planarUpperMoment 6 2 * planarUpperFit0 + planarUpperMoment 6 4 * planarUpperFit1 =
      planarUpperMoment 4 2 ∧
    0.80740956 < planarUpperFit0 ∧ planarUpperFit0 < 0.80740958 ∧
    0.19727475 < planarUpperFit1 ∧ planarUpperFit1 < 0.19727477 := by
  exact planar_fit_from_evidence planar_measured_evidence

theorem planarStar_polarDelta_enclosed (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody) :
    0.0560243 < polarDelta K ∧ polarDelta K < 0.0560246 := by
  exact planar_delta_from_evidence planar_measured_evidence K hK

theorem planarStar_explicit_upper_ratio :
    turanConstant ((2 : ℝ) • planarStarBody) / (volume planarStarBody).toReal < 1.02081 := by
  exact planar_upper_from_evidence planar_measured_evidence

theorem planarStar_explicit_ratio_interval :
    let R := turanConstant ((2 : ℝ) • planarStarBody) / (volume planarStarBody).toReal
    1 + 5 / 10^45 < R ∧ R < 1.02081 := by
  exact ⟨planarStar_explicit_lower_ratio,planarStar_explicit_upper_ratio⟩

end TuranConvex
