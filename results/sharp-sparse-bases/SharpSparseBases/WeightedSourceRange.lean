module
public import SharpSparseBases.WeightedUpper

@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic.Parameters
variable {d:ℕ} (P:Parameters d)

noncomputable def sourceAmax (Δ:ℕ→ℝ) (n:ℕ) : ℝ :=
  (⌈((d+2:ℕ):ℝ)^2*Δ n⌉₊:ℕ)

theorem sourceAmax_bounds (Δ:ℕ→ℝ) (hΔ:∀ᶠ n in atTop,1≤Δ n) :
    ∀ᶠ n in atTop,1≤sourceAmax (d:=d) Δ n ∧
      sourceAmax (d:=d) Δ n≤2*((d+2:ℕ):ℝ)^2*Δ n := by
  filter_upwards [hΔ] with n hn
  unfold sourceAmax
  have h : 1≤((d+2:ℕ):ℝ)^2*Δ n := by
    have hd:1≤((d+2:ℕ):ℝ) := by exact_mod_cast (show 1≤d+2 by omega)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) hn
  refine ⟨h.trans (Nat.le_ceil _),?_⟩
  have hh := Nat.ceil_lt_add_one (show 0≤((d+2:ℕ):ℝ)^2*Δ n by positivity)
  linarith

theorem sourceAmax_small (Δ:ℕ→ℝ) (hΔ:∀ᶠ n in atTop,1≤Δ n)
    (hJ:Tendsto P.J atTop atTop)
    (hsmall:Tendsto (fun n=>Real.log (Δ n)/P.J n) atTop (𝓝 0)) :
    Tendsto (fun n=>Real.log (sourceAmax (d:=d) Δ n)/P.J n) atTop (𝓝 0) := by
  let C : ℝ := 2*((d+2:ℕ):ℝ)^2
  have hC:0<C:=by positivity
  have ht := (tendsto_const_nhds (x:=Real.log C)).div_atTop hJ
  have ht' : Tendsto (fun n=>Real.log C/P.J n+Real.log (Δ n)/P.J n) atTop (𝓝 0) := by simpa using ht.add hsmall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) ht'
  · filter_upwards [sourceAmax_bounds (d:=d) Δ hΔ,hJ.eventually_gt_atTop 0] with n hn hJ
    exact div_nonneg (Real.log_nonneg hn.1) hJ.le
  · filter_upwards [sourceAmax_bounds (d:=d) Δ hΔ,hJ.eventually_gt_atTop 0,hΔ] with n hn hj hΔ
    have hh := Real.log_le_log (zero_lt_one.trans_le hn.1) hn.2
    rw [show 2*((d+2:ℕ):ℝ)^2*Δ n = C*Δ n by rfl,
      Real.log_mul hC.ne' (zero_lt_one.trans_le hΔ).ne'] at hh
    rw [←add_div]
    exact div_le_div_of_nonneg_right hh hj.le

/-- Original weights W_i ≥ 1, log W_i=o(log N), with their actual attained
maximum, supply every fixed-range condition. The dyadic thinning cap is
the literal integer ceiling ceil(h² Δ) and has log=o(J). -/
theorem fixedRange_of_source (Δ:ℕ→ℝ) (hN:Tendsto P.N atTop atTop)
    (hm:∀ᶠ n in atTop,0<P.m n)
    (hW:∀i,∀ᶠ n in atTop,1≤P.W i n ∧ P.W i n≤P.Wmax n)
    (hWscale:∀i,LogScale P.N (P.W i) 0)
    (hmax:∀ᶠ n in atTop,∃i,P.Wmax n=P.W i n)
    (hJ:Tendsto P.J atTop atTop) (hJsmall:Tendsto (fun n=>P.J n/P.L n) atTop (𝓝 0))
    (hΔ:∀ᶠ n in atTop,1≤Δ n)
    (hΔsmall:Tendsto (fun n=>Real.log (Δ n)/P.J n) atTop (𝓝 0)) :
    P.FixedRange (sourceAmax (d:=d) Δ) := by
  have hmax1 : ∀ᶠ n in atTop,1≤P.Wmax n := (hW (Fin.last d)).mono fun _ h=>h.1.trans h.2
  have hPi : LogScale P.N P.Pi 0 := by
    change LogScale P.N (fun n=>∏i,P.W i n) 0
    simpa using LogScale.prod hN (Finset.univ:Finset (Fin (d+1))) P.W (fun _=>0) (fun i _=>hWscale i)
  have hupper : ∀ᶠ n in atTop,P.Wmax n≤P.Pi n := by
    filter_upwards [Filter.eventually_all.mpr hW,hmax] with n hn hmax
    obtain ⟨i,hi⟩:=hmax
    rw [hi]
    unfold Pi
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact le_mul_of_one_le_left (zero_le_one.trans (hn i).1) (Finset.one_le_prod₀ fun j _=>(hn j).1)
  have hmaxscale := LogScale.squeeze hN (LogScale.const hN zero_lt_one) hPi hmax1 hupper
  exact ⟨hN,hm,hW,hmax1,hmaxscale,hJ,hJsmall,
    (sourceAmax_bounds (d:=d) Δ hΔ).mono fun _ h=>h.1,P.sourceAmax_small Δ hΔ hJ hΔsmall⟩

/-- Direct source statement, with no abstract thinning-loss or maximum-weight
asymptotic premise: these are proved from the literal original hypotheses. -/
theorem weighted_cover_upper_of_source
    (R Q Δ:ℕ→ℝ)
    (hNtop:Tendsto P.N atTop atTop) (hmpos:∀ᶠ n in atTop,0<P.m n)
    (hW:∀i,∀ᶠ n in atTop,1≤P.W i n ∧ P.W i n≤P.Wmax n)
    (hWscale:∀i,LogScale P.N (P.W i) 0)
    (hmax:∀ᶠ n in atTop,∃i,P.Wmax n=P.W i n)
    (hJ:Tendsto P.J atTop atTop) (hJsmall:Tendsto (fun n=>P.J n/P.L n) atTop (𝓝 0))
    (hΔ:∀ᶠ n in atTop,1≤Δ n)
    (hΔsmall:Tendsto (fun n=>Real.log (Δ n)/P.J n) atTop (𝓝 0))
    (hR:LogScale P.N R 1) (hQ:LogScale P.N Q 0)
    (N:ℕ→ℕ) (X C:ℕ→Type) (Z:ℕ→Fin d→Type)
    [∀n,Fintype (X n)] [∀n,DecidableEq (X n)]
    [∀n,Fintype (C n)] [∀n,DecidableEq (C n)]
    [∀n i,Fintype (Z n i)] [∀n i,DecidableEq (Z n i)] [∀n i,Nonempty (Z n i)]
    (E:∀n,C n→Finset (GridCell (X n) (Fin (N n)) (Z n)))
    (μ:∀ n, C n→GridCell (X n) (Fin (N n)) (Z n)→ℝ)
    (hN:∀n,(N n:ℝ)=P.N n) (hm:∀n,(Fintype.card (C n):ℝ)=P.m n)
    (hRn:∀n,(Fintype.card (X n):ℝ)=R n)
    (hRN:∀ᶠ n in atTop,(Fintype.card (X n):ℝ)≤P.N n)
    (hZ:∀ᶠ n in atTop,∀i,1/(Fintype.card (Z n i):ℝ)≤Q n/P.N n)
    (hμ:∀n c,RequestMass (E n c) (μ n c))
    (hcoll:∀ᶠ n in atTop,∀c i,collisionProbability
      (fun j=>gridDelete (X:=X n) (Y:=Fin (N n)) (Z:=Z n) j) (E n c) (μ n c) i≤
      Δ n/((Fintype.card (X n):ℝ)*Fintype.card (GridTuple (Z n))))
    (ζ:ℝ) (hζ:0<ζ) :
    ∀ᶠ n in atTop,∃ B:GridBox (X n) (Fin (N n)) (Z n), B.covers (E n) Finset.univ ∧
      B.cost (fun i=>P.W i n)≤(1+ζ)*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.m n*P.J n/P.L n := by
  have H := P.fixedRange_of_source Δ hNtop hmpos hW hWscale hmax hJ hJsmall hΔ hΔsmall
  have hd : ∀ᶠ n in atTop,1≤Δ n ∧ (⌈((d+2:ℕ):ℝ)^2*Δ n⌉₊:ℝ)≤sourceAmax (d:=d) Δ n :=
    hΔ.mono (fun n hn=>⟨hn,le_rfl⟩)
  exact P.weighted_cover_upper (sourceAmax (d:=d) Δ) R Q Δ H hR hQ N X C Z E μ
    hN hm hRn hRN hZ hd hμ hcoll ζ hζ

end SharpSparseBases.WeightedAsymptotic.Parameters
