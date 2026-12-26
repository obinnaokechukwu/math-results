module
public import SharpSparseBases.PrimeCounts
public import SharpSparseBases.PrimeSampling
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform small-target dyadic block cover, the actual sampled prime
construction of the integer application. -/
@[expose] public section
open Filter Real
namespace SharpSparseBases

set_option maxHeartbeats 1000000 in
/-- Every full block (M,2M] has a prime/shift box of cost
O_h(M^(1/h) log M). The sampled-list moment and repetition proof is
fully instantiated using the proved prime-counting bound. -/
theorem prime_small_block {d : ℕ} (hd : 0<d) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ M : ℕ in atTop,
      ∃ P D : Finset ℕ, (∀ p∈P,p.Prime) ∧
        PrimeShiftCovers d (↑(Finset.Ioc M (2*M))) (↑P) (↑D) ∧
        ((P.card:ℝ)+(D.card))≤C*(M:ℝ)^((d+1:ℕ):ℝ)⁻¹*log M := by
  classical
  let h := d+1
  let e : ℝ := (h:ℝ)⁻¹
  let c : ℝ := log 2/(4*d)
  let A : ℝ := (2:ℝ)^(h+d)
  let K : ℝ := (2:ℝ)^h+((2:ℝ)^h)^2+1
  let η : ℝ := 1/(2*K)
  let δ : ℝ := c/(4*A)
  have hh : 0<h := by dsimp [h]; omega
  have he : 0<e := by dsimp [e]; positivity
  have he1 : e≤1 := by dsimp [e]; apply inv_le_one_of_one_le₀; exact_mod_cast (show 1≤h by omega)
  have hc : 0<c := by dsimp [c]; positivity
  have hA : 1≤A := by dsimp [A]; exact one_le_pow₀ (by norm_num)
  have hK : 1≤K := by dsimp [K]; linarith [show 0≤(2:ℝ)^h by positivity,sq_nonneg ((2:ℝ)^h)]
  have hη : 0<η := by dsimp [η]; positivity
  have hη1 : η≤1 := by
    dsimp [η]
    apply (div_le_one (by positivity : 0<2*K)).mpr
    linarith
  have hδ : 0<δ := by dsimp [δ]; positivity
  refine ⟨4*(h:ℝ)*(2/η+1),by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ ↦ log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ M : ℕ in atTop, log (M:ℝ) ≤ δ*(M:ℝ)^(e/2) := by
    have ho := (isLittleO_log_rpow_atTop (show 0<e/2 by positivity)).comp_tendsto tendsto_natCast_atTop_atTop
    filter_upwards [ho.def hδ,eventually_ge_atTop (1:ℕ)] with M hm hM
    change ‖log (M:ℝ)‖≤δ*‖(M:ℝ)^(e/2)‖ at hm
    have hM' : (1:ℝ)≤M := by exact_mod_cast hM
    simpa only [Real.norm_of_nonneg (log_nonneg hM'),Real.norm_of_nonneg
      (rpow_nonneg (Nat.cast_nonneg M) _)] using hm
  filter_upwards [ht.eventually_ge_atTop 1,hsmall,eventually_ge_atTop (max 2 (16*d))] with M hlog hsmallM hM
  let N := 2*M
  let x : ℝ := (M:ℝ)/(2*d)
  let P := Nat.primesLE ⌊x⌋₊
  let m₀ := ⌊x⌋₊
  let X := (N:ℝ)^e
  let s := ⌈X⌉₊
  let l := ⌈2*log (M:ℝ)/η⌉₊
  let I := Finset.Ioc M (2*M)
  have hM2 : 2≤M := (le_max_left _ _).trans hM
  have hM0 : 0<(M:ℝ) := by positivity
  have hN0 : 0<N := by dsimp [N]; omega
  have hNpos : 0<(N:ℝ) := by exact_mod_cast hN0
  have hNx : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hx : 8≤x := by
    dsimp [x]
    apply (le_div_iff₀ (by positivity : 0<2*(d:ℝ))).mpr
    have hh : (16*d:ℕ)≤M := (le_max_right _ _).trans hM
    have h' : (16:ℝ)*d≤M := by exact_mod_cast hh
    linarith
  have hlogM : 0<log (M:ℝ) := by linarith
  have hxM : x≤(M:ℝ) := by
    apply div_le_self hM0.le
    have hd' : 1≤(d:ℝ) := by exact_mod_cast hd
    linarith
  have hprimes : c*(M:ℝ)/log (M:ℝ)≤(P.card:ℝ) := calc
    _ ≤ (log 2/2)*x/log (M:ℝ) := by apply le_of_eq; dsimp [c,x]; ring
    _ ≤ (log 2/2)*x/log x := div_le_div_of_nonneg_left (by positivity)
      (log_pos (by linarith)) (log_le_log (by linarith) hxM)
    _ ≤ _ := by simpa [P] using primeCounting_lower_real hx
  have hP : P.Nonempty := by
    have hp : 0<(P.card:ℝ) := lt_of_lt_of_le (by positivity) hprimes
    exact Finset.card_pos.mp (by exact_mod_cast hp)
  have hpprime : ∀ p∈P,p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  have hpm : ∀ p∈P,p≤m₀ := fun p hp ↦ (Nat.mem_primesLE.mp hp).1
  have hm0 : d*m₀≤M := by
    have hm := Nat.floor_le (show 0≤x by linarith)
    have hdm : (d:ℝ)*(m₀:ℝ)≤M := calc
      _ ≤ (d:ℝ)*x := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by dsimp [x]; field_simp; linarith
    exact_mod_cast hdm
  have hI : ∀ a∈I,d*m₀≤a ∧ a≤N := by
    intro a ha
    have ha' := Finset.mem_Ioc.mp ha
    exact ⟨hm0.trans ha'.1.le,ha'.2⟩
  have hX : 1≤X := one_le_rpow hNx he.le
  have hXpos : 0<X := by linarith
  have hXpow : X^h=(N:ℝ) := by
    dsimp [X,e]
    rw [← rpow_natCast,← rpow_mul hNpos.le,inv_mul_cancel₀ (by positivity : (h:ℝ)≠0),rpow_one]
  have hslo : X≤(s:ℝ) := Nat.le_ceil _
  have hs : 0<s := by exact_mod_cast (hXpos.trans_le hslo)
  have hshi : (s:ℝ)≤2*X := by
    have hh := Nat.ceil_lt_add_one (show 0≤X by linarith)
    dsimp [s]; linarith
  have hμlo : 1≤(s:ℝ)^h/N := by
    apply (le_div_iff₀ hNpos).mpr
    simpa only [one_mul,hXpow] using pow_le_pow_left₀ hXpos.le hslo h
  have hμhi : (s:ℝ)^h/N≤(2:ℝ)^h := by
    apply (div_le_iff₀ hNpos).mpr
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg s) hshi h
    rwa [mul_pow,hXpow] at hh
  have hpowerr : (s:ℝ)^h*s^d*X≤A*((N:ℝ)^2) := by
    have hh1 := pow_le_pow_left₀ (Nat.cast_nonneg s) hshi h
    have hh2 := pow_le_pow_left₀ (Nat.cast_nonneg s) hshi d
    calc
      _ ≤ (2*X)^h*(2*X)^d*X :=
        mul_le_mul_of_nonneg_right (mul_le_mul hh1 hh2 (by positivity) (by positivity)) hXpos.le
      _ = _ := by
        dsimp [A]
        rw [mul_pow,mul_pow]
        have heq : X^h*X^d*X=(N:ℝ)^2 := by
          calc
            _ = X^h * X^(d+1) := by rw [pow_succ]; ring
            _ = _ := by change X^h*X^h=(N:ℝ)^2; rw [hXpow]; ring
        calc
          _ = (2:ℝ)^h*2^d*(X^h*X^d*X) := by ring
          _ = _ := by rw [heq,← pow_add]
  have hlogSq : (log (M:ℝ))^2≤δ^2*X := by
    have hb := pow_le_pow_left₀ hlogM.le hsmallM 2
    rw [mul_pow] at hb
    have heq : ((M:ℝ)^(e/2))^2=(M:ℝ)^e := by
      rw [← rpow_natCast,← rpow_mul hM0.le]
      norm_num
    rw [heq] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow hM0.le
      (by dsimp [N]; push_cast; linarith) he.le) (sq_nonneg _))
  have hPC : 0<(P.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hP
  have herror : (s:ℝ)^h*s^d/(P.card:ℝ)^2≤1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hPC)).mpr
    have hpr := (div_le_iff₀ hlogM).mp hprimes
    have hpSq := pow_le_pow_left₀ (show 0≤c*(M:ℝ) by positivity) hpr 2
    rw [mul_pow,mul_pow] at hpSq
    have hXcancel : (s:ℝ)^h*s^d*(log (M:ℝ))^2≤A*(N:ℝ)^2*δ^2 := by
      calc
        _ ≤ (s:ℝ)^h*s^d*(δ^2*X) := mul_le_mul_of_nonneg_left hlogSq (by positivity)
        _ = ((s:ℝ)^h*s^d*X)*δ^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hpowerr (sq_nonneg _)
    have hconst : A*4*δ^2≤c^2 := by
      dsimp [δ]
      have hA0 : 0<A := by linarith
      field_simp
      nlinarith [mul_nonneg (sq_nonneg c) (show 0≤A-1 by linarith)]
    have hN2 : (N:ℝ)^2=4*(M:ℝ)^2 := by dsimp [N]; push_cast; ring
    have hh : (s:ℝ)^h*s^d*(log (M:ℝ))^2≤(P.card:ℝ)^2*(log (M:ℝ))^2 := calc
      _ ≤ A*(N:ℝ)^2*δ^2 := hXcancel
      _ = (A*4*δ^2)*(M:ℝ)^2 := by rw [hN2]; ring
      _ ≤ c^2*(M:ℝ)^2 := mul_le_mul_of_nonneg_right hconst (sq_nonneg _)
      _ ≤ _ := hpSq
    exact (le_of_mul_le_mul_right hh (sq_pos_of_pos hlogM)).trans_eq (one_mul _).symm
  have hnum : η*((s:ℝ)^(d+1)/N+((s:ℝ)^(d+1)/N)^2+
      (s:ℝ)^(d+1)*s^d/(P.card:ℝ)^2)≤((s:ℝ)^(d+1)/N)^2 := by
    change η*((s:ℝ)^h/N+((s:ℝ)^h/N)^2+(s:ℝ)^h*s^d/(P.card:ℝ)^2)≤((s:ℝ)^h/N)^2
    have hh := pow_le_pow_left₀ (show 0≤(s:ℝ)^h/N by positivity) hμhi 2
    have htotal : (s:ℝ)^h/N+((s:ℝ)^h/N)^2+(s:ℝ)^h*s^d/(P.card:ℝ)^2≤K := by
      dsimp [K]; linarith
    have hηK : η*K=1/2 := by dsimp [η]; field_simp
    have hm : 1≤((s:ℝ)^h/N)^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left htotal hη.le).trans (by linarith [hηK])
  have hl0 : 2*log (M:ℝ)/η≤(l:ℝ) := Nat.le_ceil _
  have hlhi : (l:ℝ)≤(2/η+1)*log (M:ℝ) := by
    have hh := Nat.ceil_lt_add_one (show 0≤2*log (M:ℝ)/η by positivity)
    dsimp [l]
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    linarith
  have hIl : (I.card:ℝ)*(1-η)^l<1 := by
    have hcard : I.card=M := by simp [I]; omega
    rw [hcard]
    have hmiss := pow_le_pow_left₀ (sub_nonneg.mpr hη1)
      (show 1-η≤exp (-η) by linarith [Real.add_one_le_exp (-η)]) l
    have hexp : (exp (-η))^l≤exp (-2*log (M:ℝ)) := by
      rw [← exp_natCast_mul]
      apply exp_le_exp.mpr
      have hh := (div_le_iff₀ hη).mp hl0
      linarith
    calc
      _ ≤ (M:ℝ)*exp (-2*log (M:ℝ)) := mul_le_mul_of_nonneg_left (hmiss.trans hexp) hM0.le
      _ = 1/(M:ℝ) := by rw [show -2*log (M:ℝ) = -(2*log (M:ℝ)) by ring,
          exp_neg,show 2*log (M:ℝ)=(2:ℕ)*log (M:ℝ) by norm_num,exp_natCast_mul,exp_log hM0]; field_simp
      _ < _ := (div_lt_one hM0).mpr (by exact_mod_cast (show 1<M by omega))
  obtain ⟨P',D,hsub,hcov,hcost⟩ := sampled_prime_box hd hs hN0 hP hpprime hpm hI hη hη1 hnum hIl
  refine ⟨P',D,fun p hp ↦ hpprime p (hsub hp),hcov,?_⟩
  have hXle : X≤2*(M:ℝ)^e := by
    dsimp [X,N]
    push_cast
    rw [mul_rpow (by norm_num) hM0.le]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le (by norm_num) he1).trans_eq (rpow_one _)) (by positivity)
  have hsM : (s:ℝ)≤4*(M:ℝ)^e := hshi.trans (by linarith)
  have hcost' : ((P'.card:ℝ)+(D.card:ℝ))≤(h:ℝ)*s*l := by exact_mod_cast hcost
  apply hcost'.trans
  calc
    _ ≤ (h:ℝ)*(4*(M:ℝ)^e)*((2/η+1)*log (M:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsM (by positivity)) hlhi (by positivity) (by positivity)
    _ = _ := by ring

end SharpSparseBases
