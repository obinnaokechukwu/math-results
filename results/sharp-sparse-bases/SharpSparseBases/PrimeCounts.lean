module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Elementary prime-counting and proportional interval density.
The Mathlib Chebyshev bounds used here are the elementary binomial estimates;
no prime number theorem is imported. -/
@[expose] public section
open Real
namespace SharpSparseBases

noncomputable def primeInterval (a b : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊b⌋₊) \ (Nat.primesLE ⌊a⌋₊)

theorem primeInterval_card {a b : ℝ} (hab : a ≤ b) :
    (primeInterval a b).card = Nat.primeCounting ⌊b⌋₊ - Nat.primeCounting ⌊a⌋₊ := by
  unfold primeInterval
  rw [Finset.card_sdiff_of_subset]
  · simp
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono hab),
      (Nat.mem_primesLE.mp hp).2⟩

theorem primeInterval_mem {a b : ℝ} {p : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p ∈ primeInterval a b ↔ p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  simp only [primeInterval, Finset.mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff ha,
    Nat.le_floor_iff hb]
  constructor
  · rintro ⟨⟨hpB,hp⟩, hn⟩
    exact ⟨hp, lt_of_not_ge (fun h ↦ hn ⟨h,hp⟩),hpB⟩
  · rintro ⟨hp,hpa,hpb⟩
    exact ⟨⟨hpb,hp⟩,fun h ↦ (not_le_of_gt hpa) h.1⟩

/-- The lower Chebyshev estimate on the real interval endpoint. -/
theorem primeCounting_lower_real {x : ℝ} (hx : 8 ≤ x) :
    (log 2 / 2) * x / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hpos : 0 < x := by linarith
  have hfloor : (x / 2 : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one x
    linarith
  have hf4 : 4 ≤ ⌊x⌋₊ := by exact_mod_cast (show (4:ℝ) ≤ ((⌊x⌋₊:ℕ):ℝ) by linarith)
  have hlog : 0 < log ((⌊x⌋₊ : ℕ) : ℝ) := log_pos (by exact_mod_cast (show 1 < ⌊x⌋₊ by omega))
  have hlogx : 0 < log x := log_pos (by linarith)
  calc
    _ ≤ ((⌊x⌋₊:ℕ):ℝ) * log 2 / log x := by
      apply div_le_div_of_nonneg_right _ hlogx.le
      nlinarith [mul_le_mul_of_nonneg_right hfloor (log_nonneg (by norm_num : (1:ℝ)≤2))]
    _ ≤ ((⌊x⌋₊:ℕ):ℝ) * log 2 / log ((⌊x⌋₊:ℕ):ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hlog
        (log_le_log (by positivity) (Nat.floor_le hpos.le))
    _ ≤ _ := Chebyshev.pi_ge_of_four_le hf4

/-- The upper bound from prime splitting at sqrt x, with a convenient constant. -/
theorem primeCounting_upper_real {x : ℝ} (hx : 1 < x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (2*log 4+2)*x/log x := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < log x := log_pos hx
  have hs : 0 < sqrt x := sqrt_pos.2 hx0
  have hslog : log (sqrt x) = log x / 2 := log_sqrt hx0.le
  have hsbound : sqrt x ≤ 2*x/log x := by
    apply (le_div_iff₀ hlog).mpr
    have h := log_le_sub_one_of_pos hs
    have h2 : log x ≤ 2*sqrt x := by linarith
    calc
      _ ≤ sqrt x * (2*sqrt x) := mul_le_mul_of_nonneg_left h2 hs.le
      _ = 2*x := by nlinarith [sq_sqrt hx0.le]
  calc
    _ ≤ log 4 * x / log (sqrt x) + sqrt x := Chebyshev.pi_le_log4_mul_div hx
    _ ≤ (2*log 4+2)*x/log x := by
      rw [hslog]
      have heq : log 4 * x / (log x / 2) = 2*log 4*x/log x := by ring
      rw [heq]
      calc
        _ ≤ 2*log 4*x/log x + 2*x/log x := add_le_add_right hsbound _
        _ = _ := by ring

/-- A proportional interval contains a positive multiple of x/log x primes. -/
theorem primeCounting_proportional_interval :
    ∃ c C : ℝ, 0<c ∧ c<1 ∧ 0<C ∧
      ∀ᶠ x : ℝ in Filter.atTop, C*x/log x ≤ ((primeInterval (c*x) x).card:ℝ) := by
  let K : ℝ := 2*log 4+2
  let c : ℝ := log 2/(8*K)
  have hK : 0<K := by dsimp [K]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have hc1 : c<1 := by
    dsimp [c]
    apply (div_lt_one (by positivity : 0<8*K)).mpr
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    dsimp [K]
    have hn : 0≤log (4:ℝ) := log_nonneg (by norm_num)
    linarith
  refine ⟨c,log 2/4,hc,hc1,by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max 8 (max (2/c) (1/c^2)))] with x h
  have hx8 : 8≤x := (le_max_left _ _).trans h
  have hx : 0<x := by linarith
  have hx2 : 2/c≤x := (le_max_left _ _).trans ((le_max_right _ _).trans h)
  have hxpow : 1/c^2≤x := (le_max_right _ _).trans ((le_max_right _ _).trans h)
  have hcx : 1<c*x := by
    have : 2≤c*x := by
      have hh := (div_le_iff₀ hc).mp hx2
      nlinarith
    linarith
  have hlog : 0<log x := log_pos (by linarith)
  have hlogcx : 0<log (c*x) := log_pos hcx
  have hhalf : log x / 2 ≤ log (c*x) := by
    have h1 : 1≤c^2*x := by
      have hh := (div_le_iff₀ (sq_pos_of_pos hc)).mp hxpow
      nlinarith
    have h2 := log_nonneg h1
    rw [log_mul (by positivity) hx.ne', log_pow] at h2
    rw [log_mul hc.ne' hx.ne']
    push_cast at h2
    linarith
  have hle : c*x≤x := by nlinarith
  have hu : (Nat.primeCounting ⌊c*x⌋₊:ℝ) ≤ (log 2/4)*x/log x := calc
    _ ≤ K*(c*x)/log (c*x) := primeCounting_upper_real hcx
    _ ≤ K*(c*x)/(log x/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
    _ = _ := by
      dsimp [c]
      field_simp
      ring
  have hl := primeCounting_lower_real hx8
  rw [primeInterval_card hle, Nat.cast_sub (Nat.monotone_primeCounting (Nat.floor_mono hle))]
  linarith [show (log 2/2)*x/log x = 2*((log 2/4)*x/log x) by ring]

end SharpSparseBases
