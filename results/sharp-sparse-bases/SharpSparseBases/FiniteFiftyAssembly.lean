module
public import SharpSparseBases.FiniteFiftyParameters
public import SharpSparseBases.UnweightedPivot
public import SharpSparseBases.UnweightedWitness
import all SharpSparseBases.WitnessGreedy

/-! # Finite-50 actual two-factor cover. -/
@[expose] public section
namespace SharpSparseBases
namespace FiniteFifty
open Real
universe u
abbrev EmptyMiddle := fun _ : Fin 0 => PUnit.{u+1}

variable {X A Y : Type u} [Fintype A] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq X] [DecidableEq Y]

/-- Two-factor solved table coverage; the empty intermediate tuple is unique. -/
noncomputable def pairCover (T : SolvedTable X A EmptyMiddle Y)
    (R : Finset X) (C : Finset Y) : Finset A :=
  Finset.univ.filter fun a => ∃ x∈R, T.F x a (fun i => Fin.elim0 i)∈C

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq X] in
theorem mem_pairCover (T : SolvedTable X A EmptyMiddle Y) (R : Finset X)
    (C : Finset Y) (a : A) :
    a∈pairCover T R C ↔ ∃ x∈R, T.F x a (fun i => Fin.elim0 i)∈C := by
  classical
  simp [pairCover]

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq X] in
theorem pairCover_mono (T : SolvedTable X A EmptyMiddle Y)
    {R R' : Finset X} {C C' : Finset Y} (hR : R⊆R') (hC : C⊆C') :
    pairCover T R C⊆pairCover T R' C' := by
  intro a ha
  obtain ⟨x,hx,hy⟩ := (mem_pairCover T R C a).mp ha
  exact (mem_pairCover T R' C' a).mpr ⟨x,hR hx,hC hy⟩

def restrictTargets (T : SolvedTable X A EmptyMiddle Y) (S : Finset A) :
    SolvedTable X {a // a∈S} EmptyMiddle Y where
  F x a z := T.F x a.val z
  injective_row _ _ := T.injective_row _ _
  injective_target x z := fun _a _b h => Subtype.ext (T.injective_target x z h)
  injective_middle _x _a _z i := Fin.elim0 i

/-- Actual uncovered target threshold step, retaining the full marked moment as
the sole pending analytic-combinatorial input. -/
theorem step_of_moment [Nonempty X] [Nonempty A] [Nonempty Y]
    (T : SolvedTable X A EmptyMiddle Y) (L : ℝ) (hL : 250≤L)
    (hX : (Fintype.card X:ℝ)=exp L) (hY : (Fintype.card Y:ℝ)=exp L)
    (hrlo : exp (L/2)/L < (Fintype.card A:ℝ))
    (hrhi : (Fintype.card A:ℝ)≤exp (L/2))
    (hmoment : (∀ x, ((Finset.univ.filter fun y : X => y≠x ∧ HParam L (Fintype.card A)<overlapTotal T x y).card)<SParam L) →
      ∀ a, uniformMean (fun s : UnweightedSample EmptyMiddle Y (bParam L (Fintype.card A)) =>
        (totalMarkedCount (k:=kParam L) T a s)^2) ≤
        momentCParam L (Fintype.card A)*(muParam L (Fintype.card A))^2) :
    ∃ R : Finset X, ∃ C : Finset Y, 0<(pairCover T R C).card ∧
      ((R.card:ℝ)+C.card)≤(33*log L/L)*((pairCover T R C).card:ℝ) := by
  classical
  let r := Fintype.card A
  let b := bParam L r
  let k := kParam L
  let H := HParam L r
  let P := SParam L
  let s := sParam L r
  obtain ⟨hk3,_,_,hkb,_,_⟩ := parameters_legal hL hrlo hrhi
  have hp : 0<L := by linarith
  have hlog : 0<log L := log_pos (by linarith)
  have hk : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hr : 0<(r:ℝ) := (div_pos (exp_pos _) hp).trans hrlo
  have hH : 0<H := by unfold H HParam; positivity
  have hcost := (cost_ratio_and_finish hL hrlo hrhi).1
  by_cases hhigh : ∃ x : X, P≤(Finset.univ.filter fun y : X => y≠x ∧ H<overlapTotal T x y).card
  · obtain ⟨x,hx⟩ := hhigh
    let neigh := Finset.univ.filter fun y : X => y≠x ∧ H<overlapTotal T x y
    obtain ⟨hs,hsP,_,hrow,hcol⟩ := pivot_parameters hL hrlo hrhi
    obtain ⟨z,R,C,_,hRc,hpos,hc⟩ := commonRow_pivot_no_intermediate T x neigh H 1 hH (by norm_num)
      (fun y hy => ((Finset.mem_filter.mp hy).2).2) (show 0<s from hs) (hsP.trans hx)
    let C' := C.map ⟨Subtype.val,Subtype.val_injective⟩
    have hCC : C'.card=C.card := Finset.card_map _
    have hsubset : pivotCovered T x z R C⊆pairCover T R C' := by
      intro a ha
      obtain ⟨y,hy,l,hl,he⟩ := (pivotCovered_mem T x z R C a).mp ha
      refine (mem_pairCover T R C' a).mpr ⟨y,hy,?_⟩
      rw [show (fun i : Fin 0 => Fin.elim0 i)=z by exact Subsingleton.elim _ _,he]
      exact Finset.mem_map.mpr ⟨l,hl,rfl⟩
    have hcard := Finset.card_le_card hsubset
    refine ⟨R,C',hpos.trans_le hcard,?_⟩
    have hc' : ((R.card:ℝ)+C'.card)≤(4/H*((s:ℝ)+(r:ℝ)/s))*((pivotCovered T x z R C).card:ℝ) := by
      simpa [hCC,hRc,r] using hc
    have hratio : 4/H*((s:ℝ)+(r:ℝ)/s)≤33*log L/L := by
      have he : 4/H*((s:ℝ)+(r:ℝ)/s)=4*(s:ℝ)/H+4*(r:ℝ)/(H*s) := by ring
      rw [he]
      have h' : 4*(s:ℝ)/H+4*(r:ℝ)/(H*s)≤1/(2*k)+1/(2*k) := add_le_add hrow hcol
      have h'' : 1/(2*k)+1/(2*k)≤2/k+5/L := by
        rw [show 1/(2*(k:ℝ))+1/(2*k)=1/k by ring]
        exact (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤2) hk.le).trans (le_add_of_nonneg_right (by positivity))
      exact h'.trans (h''.trans hcost)
    exact hc'.trans (mul_le_mul hratio (by exact_mod_cast hcard) (by positivity) (by positivity))
  · have hlow : ∀ x, ((Finset.univ.filter fun y : X => y≠x ∧ H<overlapTotal T x y).card)<P := by
      intro x; exact Nat.lt_of_not_ge (fun hx => hhigh ⟨x,hx⟩)
    have hC := momentC_parameter_bound hL hrlo hrhi
    have hm' := hmoment hlow
    let μ := muParam L r
    have hμ : 0<μ := (exp_pos _).trans_le (mu_parameter_bound hL hrlo hrhi)
    have hM : ∀ a, uniformMean (fun t : UnweightedSample EmptyMiddle Y b =>
        (totalMarkedCount (k:=k) T a t)^2) ≤ (6/5:ℝ)*
        ((Fintype.card X:ℝ)*(((Fintype.card A-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)^(0+1)/(Fintype.card Y:ℝ)^k))^2 := by
      intro a
      have he : ((Fintype.card X:ℝ)*(((Fintype.card A-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)^(0+1)/(Fintype.card Y:ℝ)^k))=μ := by
        rw [hX,hY]
        simp only [μ,muParam,r,b,k,Nat.zero_add,pow_one]
        ring
      rw [he]
      exact (hm' a).trans (mul_le_mul_of_nonneg_right hC.le (sq_nonneg _))
    obtain ⟨draw,R,hcov,hRcost⟩ := unweightedGreedy T (show 0<k by omega) hkb
      (hkb.trans (parameters_legal hL hrlo hrhi).2.2.2.2.1)
      (1/2) (6/5) (by norm_num) (by norm_num) (by norm_num) hM
    let C := Finset.univ.image draw.2
    have hCcard : C.card≤b := Finset.card_image_le.trans (by simp [b,r])
    have hsub : coveredRows (fun x => sampleRowCover T x draw) R⊆pairCover T R C := by
      intro a ha
      unfold coveredRows at ha
      obtain ⟨x,hx,ha⟩ := Finset.mem_biUnion.mp ha
      simp only [sampleRowCover,Finset.mem_filter,Finset.mem_univ,true_and] at ha
      obtain ⟨z,_,j,hj⟩ := ha
      refine (mem_pairCover T R C a).mpr ⟨x,hx,?_⟩
      rw [show (fun i : Fin 0 => Fin.elim0 i)=z by exact Subsingleton.elim _ _,←hj]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    have hcard := Finset.card_le_card hsub
    let v : ℝ := (pairCover T R C).card
    have hcardR : ((coveredRows (fun x => sampleRowCover T x draw) R).card:ℝ)≤v := by unfold v; exact_mod_cast hcard
    have hr5 : (r:ℝ)≤5*v := by
      change (1/2:ℝ)^2*(r:ℝ)/(6/5)≤_ at hcov
      norm_num at hcov
      nlinarith
    have hv : 0<v := by nlinarith
    have hcR : (R.card:ℝ)≤2*v/k := by
      apply (le_div_iff₀ hk).mpr
      have hcard' : ((coveredRows (fun x => sampleRowCover T x draw) R).card:ℝ)≤v := hcardR
      norm_num at hRcost
      nlinarith
    have hb : (b:ℝ)≤r/L := Nat.floor_le (by positivity)
    have hcC : (C.card:ℝ)≤5*v/L := by
      apply (le_div_iff₀ hp).mpr
      have hb' := (le_div_iff₀ hp).mp hb
      nlinarith [mul_le_mul_of_nonneg_right (show (C.card:ℝ)≤b by exact_mod_cast hCcard) hp.le]
    refine ⟨R,C,by unfold v at hv; exact_mod_cast hv,?_⟩
    calc
      _ ≤ 2*v/k+5*v/L := add_le_add hcR hcC
      _ = (2/k+5/L)*v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcost hv.le

/-- The exact remaining moment estimate, uniformly for all residual
target sets meeting the finite parameter range. -/
def LowOverlapMoment (T : SolvedTable X A EmptyMiddle Y) (L : ℝ) : Prop :=
  ∀ S : Finset A, exp (L/2)/L < (S.card:ℝ) → (S.card:ℝ)≤exp (L/2) →
    (∀ x, ((Finset.univ.filter fun y : X => y≠x ∧
      HParam L S.card<overlapTotal (restrictTargets T S) x y).card)<SParam L) →
    ∀ a : {a // a∈S}, uniformMean (fun t : UnweightedSample EmptyMiddle Y (bParam L (Fintype.card {a // a∈S})) =>
      (totalMarkedCount (k:=kParam L) (restrictTargets T S) a t)^2) ≤
      momentCParam L S.card * (muParam L S.card)^2

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq X] in
/-- True one-row finishing option, with columns equal to the image of the
remaining requested symbols. -/
theorem finish_pair [Nonempty X] (T : SolvedTable X A EmptyMiddle Y) (S : Finset A) :
    ∃ R : Finset X, ∃ C : Finset Y, S⊆pairCover T R C ∧ R.card+C.card≤1+S.card := by
  classical
  let x : X := Classical.choice inferInstance
  let C := S.image (fun a => T.F x a (fun i => Fin.elim0 i))
  refine ⟨{x},C,?_,?_⟩
  · intro a ha
    exact (mem_pairCover T {x} C a).mpr ⟨x,Finset.mem_singleton_self _,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  · simpa using Nat.add_le_add_left (Finset.card_image_le : C.card≤S.card) 1

/-- Exact lifted positive-coverage step in the original target alphabet. -/
theorem residual_step [Nonempty X] [Nonempty Y]
    (T : SolvedTable X A EmptyMiddle Y) (L : ℝ) (hL : 250≤L)
    (hX : (Fintype.card X:ℝ)=exp L) (hY : (Fintype.card Y:ℝ)=exp L)
    (hmoment : LowOverlapMoment T L) (S : Finset A)
    (hrlo : exp (L/2)/L<(S.card:ℝ)) (hrhi : (S.card:ℝ)≤exp (L/2)) :
    ∃ R : Finset X, ∃ C : Finset Y, 0<(S∩pairCover T R C).card ∧
      ((R.card:ℝ)+C.card)≤(33*log L/L)*((S∩pairCover T R C).card:ℝ) := by
  classical
  have hS : S.Nonempty := Finset.card_pos.mp (by
    have hp : 0<L := by linarith
    exact_mod_cast (div_pos (exp_pos _) hp).trans hrlo)
  let : Nonempty {a // a∈S} := ⟨⟨Classical.choose hS,Classical.choose_spec hS⟩⟩
  have hcard : Fintype.card {a // a∈S}=S.card := Fintype.card_coe _
  obtain ⟨R,C,hpos,hcost⟩ := step_of_moment (restrictTargets T S) L hL hX hY
    (by rwa [hcard]) (by rwa [hcard]) (by
      simpa only [hcard] using hmoment S hrlo hrhi)
  have he : (pairCover (restrictTargets T S) R C).image Subtype.val = S∩pairCover T R C := by
    ext a
    simp only [Finset.mem_image,Finset.mem_inter,mem_pairCover]
    constructor
    · rintro ⟨v,⟨x,hx,hy⟩,rfl⟩
      exact ⟨v.property,x,hx,hy⟩
    · rintro ⟨ha,x,hx,hy⟩
      exact ⟨⟨a,ha⟩,⟨x,hx,hy⟩,rfl⟩
  have hc : (S∩pairCover T R C).card=(pairCover (restrictTargets T S) R C).card := by
    rw [←he,Finset.card_image_of_injective _ Subtype.val_injective]
  exact ⟨R,C,hc.symm ▸ hpos, by rwa [hc]⟩

/-- Finite actual iteration by strict decrease of the unserved target count.
Rows and columns are combined by a paid union, never by an assumed cover. -/
theorem iterate_large [Nonempty X] [Nonempty Y]
    (T : SolvedTable X A EmptyMiddle Y) (L : ℝ) (hL : 250≤L)
    (hX : (Fintype.card X:ℝ)=exp L) (hY : (Fintype.card Y:ℝ)=exp L)
    (hmoment : LowOverlapMoment T L) (S : Finset A) (hrhi : (S.card:ℝ)≤exp (L/2)) :
    ∃ R : Finset X, ∃ C : Finset Y, S⊆pairCover T R C ∧
      ((R.card:ℝ)+C.card)≤(33*log L/L)*(S.card:ℝ)+1+exp (L/2)/L := by
  classical
  have hp : 0<L := by linarith
  have hK : 0≤33*log L/L := by
    have : 0<log L := log_pos (by linarith)
    positivity
  let P (n : ℕ) := ∀ S : Finset A, S.card=n → (S.card:ℝ)≤exp (L/2) →
    ∃ R : Finset X, ∃ C : Finset Y, S⊆pairCover T R C ∧
      ((R.card:ℝ)+C.card)≤(33*log L/L)*(S.card:ℝ)+1+exp (L/2)/L
  have hall : ∀ n,P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hS hn
      by_cases hfinish : (S.card:ℝ)≤exp (L/2)/L
      · obtain ⟨R,C,hcov,hc⟩ := finish_pair T S
        refine ⟨R,C,hcov,?_⟩
        have hc' : ((R.card:ℝ)+C.card)≤1+S.card := by exact_mod_cast hc
        nlinarith [mul_nonneg hK (show 0≤(S.card:ℝ) by positivity)]
      · obtain ⟨R,C,hpos,hcost⟩ := residual_step T L hL hX hY hmoment S (lt_of_not_ge hfinish) hn
        let U := S \ pairCover T R C
        have hsplit : U.card+(S∩pairCover T R C).card=S.card := by
          simpa only [U] using Finset.card_sdiff_add_card_inter S (pairCover T R C)
        have hlt : U.card<n := by omega
        have hu : (U.card:ℝ)≤exp (L/2) := (by exact_mod_cast (show U.card≤S.card by omega) : (U.card:ℝ)≤S.card).trans hn
        obtain ⟨R',C',hcov,hucost⟩ := ih U.card hlt U rfl hu
        refine ⟨R∪R',C∪C',?_,?_⟩
        · intro a ha
          by_cases hc : a∈pairCover T R C
          · exact pairCover_mono T Finset.subset_union_left Finset.subset_union_left hc
          · exact pairCover_mono T Finset.subset_union_right Finset.subset_union_right
              (hcov (Finset.mem_sdiff.mpr ⟨ha,hc⟩))
        · have hR : ((R∪R').card:ℝ)≤R.card+R'.card := by exact_mod_cast Finset.card_union_le R R'
          have hC : ((C∪C').card:ℝ)≤C.card+C'.card := by exact_mod_cast Finset.card_union_le C C'
          have he : (U.card:ℝ)+(S∩pairCover T R C).card=S.card := by exact_mod_cast hsplit
          have hmul := congrArg (fun x : ℝ => (33*log L/L)*x) he
          nlinarith
  exact hall S.card S rfl hrhi

/-- Finite constant for the actual two-factor solved table, conditional only
on the exact low-overlap marked second moment. -/
theorem pair_finite_fifty_of_moment [Nonempty X] [Nonempty Y]
    (T : SolvedTable X A EmptyMiddle Y) (N : ℕ) (hN : 3≤N)
    (hX : Fintype.card X=N) (hY : Fintype.card Y=N)
    (S : Finset A) (hS : (S.card:ℝ)≤sqrt N)
    (hmoment : LowOverlapMoment T (log N)) :
    ∃ R : Finset X, ∃ C : Finset Y, S⊆pairCover T R C ∧
      ((R.card:ℝ)+C.card)≤50*sqrt N*log (log N)/log N := by
  classical
  have hN' : (3:ℝ)≤N := by exact_mod_cast hN
  have hNp : 0<(N:ℝ) := by linarith
  have hroot : exp (log (N:ℝ)/2)=sqrt N := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hNp]
    congr 1 ; ring
  by_cases hs : (N:ℝ)≤exp 250
  · obtain ⟨R,C,hcov,hcost⟩ := finish_pair T S
    refine ⟨R,C,hcov,?_⟩
    have hb := small_order_bound hN' hs
    have hrootp : 0<sqrt (N:ℝ) := sqrt_pos.2 hNp
    have hm := mul_le_mul_of_nonneg_right hb hrootp.le
    have he : (1+1/sqrt (N:ℝ))*sqrt N=1+sqrt N := by field_simp; ring
    rw [he] at hm
    have hcost' : ((R.card:ℝ)+C.card)≤1+S.card := by exact_mod_cast hcost
    exact hcost'.trans ((add_le_add_right hS 1).trans (by convert hm using 1 ; ring))
  · have hL : 250≤log (N:ℝ) := (le_log_iff_exp_le hNp).mpr (le_of_not_ge hs)
    obtain ⟨R,C,hcov,hcost⟩ := iterate_large T (log N) hL
      (by rw [hX,exp_log hNp]) (by rw [hY,exp_log hNp]) hmoment S (by rw [hroot];exact hS)
    refine ⟨R,C,hcov,?_⟩
    have hp : 0<log (N:ℝ) := log_pos (by linarith)
    have hlog : 0<log (log (N:ℝ)) := log_pos (by linarith)
    have hg := (large_log_bounds hL).1
    let v := sqrt (N:ℝ)/log N
    have hE : 1≤v := by
      unfold v
      rw [←hroot]
      apply (le_div_iff₀ hp).mpr
      have he := (large_exponential_comparisons hL).2.trans (exp_le_exp.mpr (by linarith : 3*log (N:ℝ)/8≤log N/2))
      have hh := le_self_pow₀ (by linarith : 1≤log (N:ℝ)) (by decide : 7≠0)
      simpa only [one_mul] using hh.trans he
    have hK : 0≤33*log (log (N:ℝ))/log N := by positivity
    have hmul := mul_le_mul_of_nonneg_left hS hK
    have hu : (33*log (log (N:ℝ))/log N)*sqrt N=33*v*log (log N) := by unfold v; ring
    rw [hu] at hmul
    have hF : 1+v≤17*v*log (log N) := by
      calc
        _ ≤ 2*v := by linarith
        _ ≤ v*(17*log (log N)) := by
          rw [mul_comm 2 v]
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = _ := by ring
    rw [hroot] at hcost
    calc
      _ ≤ (33*log (log (N:ℝ))/log N)*S.card+1+v := hcost
      _ ≤ 33*v*log (log N)+(1+v) := by linarith
      _ ≤ 33*v*log (log N)+17*v*log (log N) := add_le_add_right hF _
      _ = _ := by unfold v; ring

end FiniteFifty
end SharpSparseBases
