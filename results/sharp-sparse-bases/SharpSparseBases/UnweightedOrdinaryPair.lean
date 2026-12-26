module
public import SharpSparseBases.UnweightedMarkedMatching
public import SharpSparseBases.UnweightedInjectionAverage
import all SharpSparseBases.WitnessProbability
import all SharpSparseBases.WitnessGreedy
/-! # Actual normalization by the marked row mean (ordinary pairs). -/
@[expose] public section
namespace SharpSparseBases
open Real
universe u
variable {X A Y : Type u} {d b k : ℕ} {Z : Fin d→Type u}
  [Fintype A] [DecidableEq A] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]

theorem marked_pair_mean_injections (T : SolvedTable X A Z Y)
    (x y : X) (a : A) (hk : 0<k) (hkb : k≤b) (hkr : k≤Fintype.card A)
    (Q : ℝ) (hQ : 1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Y:ℝ)) :
    uniformMean (fun t : UnweightedSample Z Y b =>
      rowMarkedCount (k:=k) T x a t*rowMarkedCount (k:=k) T y a t) ≤
      (rowWitnessMean A Y d b k)^2*overlapLoss d b k (Fintype.card Y) Q*
      uniformMean (fun U : MarkedSets a k => uniformMean (fun V : MarkedSets a k =>
        matchingPolynomial (fun p : ↥U.val×↥V.val =>
          ((Fintype.card Y:ℝ)/((b-k+1:ℕ):ℝ)^(d+1))*overlapG T x y p.1.val p.2.val))) := by
  classical
  let Ω := MarkedSets a k
  let I (U : Ω) := Fin (d+1)→(↥U.val ↪ Fin b)
  let J : ℝ := (b.descFactorial k:ℝ)^(d+1)
  let K : ℝ := Fintype.card Ω
  let N : ℝ := Fintype.card Y
  let D := overlapLoss d b k N Q
  let P (U V : Ω) := matchingPolynomial (fun p : ↥U.val×↥V.val =>
          (N/((b-k+1:ℕ):ℝ)^(d+1))*overlapG T x y p.1.val p.2.val)
  let F (u v : MarkedWitness A a d b k) :=
    uniformProb (fun s => witnessSuccess T x (forgetMark u) s ∧ witnessSuccess T y (forgetMark v) s)
  have hN : 0<N := by unfold N; exact_mod_cast Fintype.card_pos (α:=Y)
  have hJ : 0<J := by unfold J; exact pow_pos (by exact_mod_cast Nat.descFactorial_pos.mpr hkb) _
  have hK : 0<K := by
    unfold K Ω
    rw [markedSymbolSets_card a hk]
    exact_mod_cast Nat.choose_pos (show k-1≤Fintype.card A-1 by omega)
  have hi (U : Ω) : (Fintype.card (I U):ℝ)=J := by
    unfold I J
    rw [Fintype.card_fun,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,U.property.1]
    push_cast; rfl
  have hE : uniformMean (fun t : UnweightedSample Z Y b =>
      rowMarkedCount (k:=k) T x a t*rowMarkedCount (k:=k) T y a t)=
      ∑ u : MarkedWitness A a d b k, ∑ v : MarkedWitness A a d b k,F u v := by
    simp only [rowMarkedCount,Finset.sum_mul,Finset.mul_sum,uniformMean_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    unfold F uniformProb
    congr 1
    funext t
    by_cases hu : witnessSuccess T x (forgetMark u) t <;> by_cases hv : witnessSuccess T y (forgetMark v) t <;> simp [hu,hv]
  have hPair (U V : Ω) :
      (∑ f : I U,∑ g : I V,F ⟨U,f⟩ ⟨V,g⟩)≤(J^2/N^(2*k))*D*P U V := by
    have h := injection_mean_bound T x y ⟨U.val,U.property.1⟩ ⟨V.val,V.property.1⟩ hkb Q hQ hsize
    change uniformMean (fun f : I U => uniformMean (fun g : I V=>F ⟨U,f⟩ ⟨V,g⟩))*N^(2*k)≤D*P U V at h
    unfold uniformMean at h
    simp_rw [hi] at h
    rw [←Finset.sum_div] at h
    have he : (∑ f : I U,∑ g : I V,F ⟨U,f⟩ ⟨V,g⟩)/J/J*N^(2*k) =
      (∑ f : I U,∑ g : I V,F ⟨U,f⟩ ⟨V,g⟩)*N^(2*k)/J^2 := by ring
    rw [he] at h
    have h1 := (div_le_iff₀ (sq_pos_of_pos hJ)).mp h
    -- rearrange only the positive normalizing denominators
    rw [show J^2/N^(2*k)*D*P U V=J^2*D*P U V/N^(2*k) by ring]
    apply (le_div_iff₀ (pow_pos hN (2*k))).mpr
    convert h1 using 1; ring
  rw [hE]
  simp_rw [Fintype.sum_sigma]
  have hsum : (∑ U : Ω,∑ V : Ω,∑ f : I U,∑ g : I V,F ⟨U,f⟩ ⟨V,g⟩)≤
      ∑ U : Ω,∑ V : Ω,(J^2/N^(2*k))*D*P U V :=
    Finset.sum_le_sum (fun U _=>Finset.sum_le_sum (fun V _=>hPair U V))
  -- The two dependent injection sums have constant sizes; commute only
  -- the independent second marked set and first position assignment.
  have hcomm : (∑ U : Ω,∑ f : I U,∑ V : Ω,∑ g : I V,F ⟨U,f⟩ ⟨V,g⟩)=
      ∑ U : Ω,∑ V : Ω,∑ f : I U,∑ g : I V,F ⟨U,f⟩ ⟨V,g⟩ := by
    apply Finset.sum_congr rfl
    intro U _
    rw [Finset.sum_comm]
  -- finish via the actual normalized mean
  have hν : rowWitnessMean A Y d b k=K*J/N^k := by
    unfold rowWitnessMean K Ω J N
    rw [markedSymbolSets_card a hk]
  have hscale : (∑ U : Ω,∑ V : Ω,(J^2/N^(2*k))*D*P U V)=
      (rowWitnessMean A Y d b k)^2*D*uniformMean (fun U : Ω=>uniformMean (P U)) := by
    rw [hν]
    unfold uniformMean
    change _=(K*J/N^k)^2*D*((∑ U : Ω,(∑ V : Ω,P U V)/K)/K)
    simp_rw [←Finset.sum_div,←Finset.mul_sum]
    rw [pow_mul]
    field_simp [hK.ne',hN.ne']
    ring
  rw [hcomm]
  exact hsum.trans_eq hscale

/-- Literal ordinary-pair inequality, manuscript formula (400). -/
theorem unweighted_ordinary_pair (T : SolvedTable X A Z Y)
    (x y : X) (hxy : x≠y) (a : A) (hk : 0<k) (hkb : k≤b)
    (hkr : k≤Fintype.card A) (hr : 2≤Fintype.card A)
    (Q H : ℝ) (hQ : 1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Y:ℝ))
    (hH : overlapTotal T x y≤H) :
    let τ := (Fintype.card Y:ℝ)/((b-k+1:ℕ):ℝ)^(d+1)
    let θ := ((k-1:ℕ):ℝ)/((Fintype.card A-1:ℕ):ℝ)
    uniformMean (fun t : UnweightedSample Z Y b =>
      rowMarkedCount (k:=k) T x a t*rowMarkedCount (k:=k) T y a t) ≤
      (rowWitnessMean A Y d b k)^2*overlapLoss d b k (Fintype.card Y) Q*
        exp (τ*θ^2*H)*(1+τ*θ*markedLeftOverlap T x y a)*(1+τ*θ*markedRightOverlap T x y a) := by
  classical
  dsimp
  let τ := (Fintype.card Y:ℝ)/((b-k+1:ℕ):ℝ)^(d+1)
  let θ := ((k-1:ℕ):ℝ)/((Fintype.card A-1:ℕ):ℝ)
  let w (p : A×A) := τ*overlapG T x y p.1 p.2
  have hτ : 0≤τ := by unfold τ; positivity
  have hθ : 0≤θ := by unfold θ; positivity
  have hw (p : A×A) : 0≤w p := mul_nonneg hτ (overlapG_nonneg T ..)
  have ha := marked_matching_average_le a hk hkr hr w hw
  have he :
      (∑ M∈matchingFamily,θ^((leftEndpoints M).erase a).card*θ^((rightEndpoints M).erase a).card*
        ∏ e∈M,w e) =
      matchingPolynomial (fun e : A×A=>θ^(if e.1=a then 0 else 1:ℕ)*θ^(if e.2=a then 0 else 1:ℕ)*w e) := by
    unfold matchingPolynomial
    apply Finset.sum_congr rfl
    intro M hM
    exact marked_matching_charge a M ((matchingFamily_mem _).mp hM) θ w
  change _≤_ at ha
  rw [he] at ha
  have hv := marked_overlap_polynomial_bound T x y hxy a τ θ H hτ hθ hH
  have hb := marked_pair_mean_injections T x y a hk hkb hkr Q hQ hsize
  have hD : 0≤overlapLoss d b k (Fintype.card Y) Q := by unfold overlapLoss; split <;> positivity
  exact hb.trans (by
    have hh := mul_le_mul_of_nonneg_left (ha.trans hv) (mul_nonneg (sq_nonneg (rowWitnessMean A Y d b k)) hD)
    simpa only [mul_assoc] using hh)

end SharpSparseBases
