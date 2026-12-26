module
public import SharpSparseBases.WeightedGridCoincidences
import Mathlib.Tactic

/-! # Source numerical scale for the intermediate-grid score
Write K=N^(1/(100h)). The source's o(1) exponents imply the
explicit margins below eventually, for fixed h. -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases

/-- The exact finite inequalities for the source choice a=8h,
U0=T/ceil(N^(1/(4h))), k=floor(U0/2), U=floor(U0).  The coarse
power envelopes leave ample slack for integer floors and ceilings. -/
theorem grid_scale_bounds (h : ℕ) (hh : 2≤h) (K R T Q G : ℝ)
    (hK : (32*(8*h):ℝ)+8≤K) (hR : 0≤R) (hRN : R≤K^(100*h))
    (hTlo : K^(100*h-101)≤T) (hThi : T≤K^(100*h-99))
    (hQ : 0≤Q) (hQK : Q≤K) (_hG : 0<G) (hGK : G≤K)
    {I : Type*} (D : Finset I) (fibre axis : I→ℝ)
    (haxis : ∀ i∈D,K^99≤axis i)
    (hfibre : ∀ i∈D,0≤fibre i ∧ fibre i*axis i=T) :
    let a := 8*h
    let N := K^(100*h)
    let q := Q/N
    let U0 := T/(⌈K^25⌉₊:ℝ)
    let k := ⌊U0/2⌋₊
    let U := ⌊U0⌋₊
    0<k ∧
      (∀ i∈D,(k:ℝ)+a*(4*fibre i)≤(U:ℝ)+1) ∧
      G*T*q≤1 ∧
      G*R^2*h*((T^2*q)^a/(k:ℝ)^a)≤1 := by
  classical
  let a := 8*h
  let N := K^(100*h)
  let q := Q/N
  let c : ℝ := ⌈K^25⌉₊
  let U0 := T/c
  let k := ⌊U0/2⌋₊
  let U := ⌊U0⌋₊
  have hK1 : 1≤K := by nlinarith only [hK,show 0≤(h:ℝ) by positivity]
  have hKp : 0<K := by linarith
  have hK8 : 8≤K := by linarith
  have ha : (8*a:ℝ)≤K := by
    unfold a
    push_cast
    nlinarith only [hK,show 0≤(h:ℝ) by positivity]
  have hhK : (h:ℝ)≤K := by
    nlinarith only [hK,show 0≤(h:ℝ) by positivity]
  have hc0 : 0<c := by
    unfold c
    exact lt_of_lt_of_le (by positivity : 0<K^25) (Nat.le_ceil _)
  have hc : c≤2*K^25 := by
    unfold c
    have h := Nat.ceil_lt_add_one (show 0≤K^25 by positivity)
    have h1 : 1≤K^25 := one_le_pow₀ hK1
    linarith
  have hTp : 0<T := lt_of_lt_of_le (by positivity) hTlo
  have hNp : 0<N := by unfold N; positivity
  have hq : 0≤q := div_nonneg hQ hNp.le
  have hU0 : 4≤U0 := by
    apply (le_div_iff₀ hc0).mpr
    have he : 25+1≤100*h-101 := by omega
    have ht : K^(25+1)≤T := (pow_le_pow_right₀ hK1 he).trans hTlo
    rw [pow_succ] at ht
    nlinarith only [hc,ht,mul_le_mul_of_nonneg_left hK8 (show 0≤K^25 by positivity)]
  have hkl : U0/4≤(k:ℝ) := by
    have hx := Nat.lt_floor_add_one (U0/2)
    change U0/2<(k:ℝ)+1 at hx
    linarith
  have hk : 0<k := by exact_mod_cast (lt_of_lt_of_le (by linarith : 0<U0/4) hkl)
  have hkp : 0<(k:ℝ) := by exact_mod_cast hk
  have hku : (k:ℝ)≤U0/2 := Nat.floor_le (by linarith)
  have hU : U0<(U:ℝ)+1 := Nat.lt_floor_add_one _
  have hbound (i : I) (hi : i∈D) : (a:ℝ)*(4*fibre i)≤U0/2 := by
    have hax : 0<axis i := lt_of_lt_of_le (by positivity) (haxis i hi)
    have haK : (16*a:ℝ)≤K := by
      unfold a
      push_cast
      nlinarith only [hK,show 0≤(h:ℝ) by positivity]
    have hm : (8*a:ℝ)*c ≤ axis i := by
      calc
        _ ≤ (8*a:ℝ)*(2*K^25) := by gcongr
        _ = (16*a:ℝ)*K^25 := by ring
        _ ≤ K*K^25 := by gcongr
        _ = K^26 := by ring
        _ ≤ K^99 := pow_le_pow_right₀ hK1 (by decide)
        _ ≤ _ := haxis i hi
    have he := mul_le_mul_of_nonneg_left hm (hfibre i hi).1
    rw [show fibre i*((8:ℝ)*a*c)=((a:ℝ)*(4*fibre i))*2*c by ring,
      (hfibre i hi).2] at he
    unfold U0
    apply (le_div_iff₀ (show 0<(2:ℝ) by norm_num)).mpr
    apply (le_div_iff₀ hc0).mpr
    exact (by nlinarith only [he])
  have hGTQ : G*T*q≤1 := by
    have huu : K^(100*h-99)*K^2≤N := by
      unfold N
      rw [←pow_add]
      exact pow_le_pow_right₀ hK1 (by omega)
    unfold q
    rw [show G*T*(Q/N)=G*T*Q/N by ring]
    apply (div_le_iff₀ hNp).mpr
    rw [one_mul]
    calc
      G*T*Q = G*T*Q := rfl
      _ ≤ K*K^(100*h-99)*K := by gcongr
      _ = K^(100*h-99)*K^2 := by ring
      _ ≤ _ := huu
  refine ⟨hk,?_,hGTQ,?_⟩
  · intro i hi
    linarith only [hku,hbound i hi,hU]
  have hTk : T/(k:ℝ)≤8*K^25 := by
    apply (div_le_iff₀ hkp).mpr
    have hdiv : T≤4*(k:ℝ)*c := by
      have hs := mul_le_mul_of_nonneg_right hkl hc0.le
      unfold U0 at hs
      field_simp [hc0.ne'] at hs
      nlinarith only [hs]
    exact hdiv.trans (calc
      _ ≤ 4*(k:ℝ)*(2*K^25) := by gcongr
      _ = _ := by ring)
  have hz : T^2*q/(k:ℝ)≤8/K^73 := by
    calc
      _ = (T/(k:ℝ))*T*Q/N := by unfold q; field_simp [hNp.ne',hkp.ne']
      _ ≤ (8*K^25)*K^(100*h-99)*K/N := by gcongr
      _ = 8/K^73 := by
        have he : 25+(100*h-99)+1+73=100*h := by omega
        unfold N
        field_simp [hKp.ne']
        rw [←pow_add]
        congr 1
        omega
  have hza : T^2*q/(k:ℝ)≤1/K^72 := hz.trans (by
    have hpow : 0<K^72 := by positivity
    rw [show K^73=K^72*K by ring]
    apply (div_le_div_iff₀ (by positivity) hpow).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hK8 hpow.le])
  rw [←div_pow]
  calc
    _ ≤ K*N^2*K*(1/K^72)^a := by gcongr
    _ ≤ 1 := by
      have he : 2+100*h*2≤72*a := by unfold a; omega
      unfold N
      rw [div_pow,one_pow,←pow_mul,←pow_mul]
      have hn : 0<K^(72*a) := by positivity
      rw [mul_one_div]
      apply (div_le_iff₀ hn).mpr
      rw [one_mul]
      calc
        _ = K^(2+100*h*2) := by rw [pow_add]; ring
        _ ≤ _ := pow_le_pow_right₀ hK1 he

/-- The two numerical penalties are each at most RT/G; the source
cell count yields the stronger 8RT/G first moment. -/
theorem grid_score_from_scale (R T G q M : ℝ) (hR : 0≤R) (hT : 0≤T) (hG : 0<G)
    (hq : 0≤q) (a k d h : ℕ) (hd : d≤h)
    (h1 : G*T*q≤1) (h2 : G*R^2*h*((T^2*q)^a/(k:ℝ)^a)≤1)
    (hM : 8*R*T/G≤M) :
    4*R*T/G≤M-R*T^2*q-R*T*(R^2*d*((T^2*q)^a/(k:ℝ)^a)) := by
  have hd' : (d:ℝ)≤h := by exact_mod_cast hd
  have hx : R*T^2*q≤R*T/G := by
    apply (le_div_iff₀ hG).mpr
    have he := mul_le_mul_of_nonneg_left h1 (mul_nonneg hR hT)
    nlinarith only [he]
  have h2' : G*R^2*d*((T^2*q)^a/(k:ℝ)^a)≤1 := by
    exact (by gcongr : G*R^2*d*((T^2*q)^a/(k:ℝ)^a)≤G*R^2*h*((T^2*q)^a/(k:ℝ)^a)).trans h2
  have hy : R*T*(R^2*d*((T^2*q)^a/(k:ℝ)^a))≤R*T/G := by
    apply (le_div_iff₀ hG).mpr
    have he := mul_le_mul_of_nonneg_left h2' (mul_nonneg hR hT)
    nlinarith only [he]
  have hnon : 0≤R*T/G := by positivity
  rw [show 8*R*T/G=8*(R*T/G) by ring] at hM
  rw [show 4*R*T/G=4*(R*T/G) by ring]
  linarith only [hx,hy,hM,hnon]

section GridScale
universe u
variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)] {b : Fin d→ℕ}

/-- The source grid lemma through the retained rows, with literal
ceil/floor choices and only the explicit size envelopes from the
manuscript's exponent ledger. The score and pair counts are not premises. -/
theorem grid_trimmed_from_power_envelopes {E : C→Finset (GridCell X Y Z)}
    (hL : PartialGridLatin E) (F : Finset (GridCell X Y Z)) (hF : F⊆MarkedCells E)
    (K Q G : ℝ) (hK : (32*(8*(d+2)):ℝ)+8≤K)
    (hRN : (Fintype.card X:ℝ)≤K^(100*(d+2))) (hR : 0<Fintype.card X)
    (hTlo : K^(100*(d+2)-101)≤(Fintype.card C:ℝ)*Fintype.card (GridIndex b))
    (hThi : (Fintype.card C:ℝ)*Fintype.card (GridIndex b)≤K^(100*(d+2)-99))
    (hQ : 0≤Q) (hQK : Q≤K) (hG : 0<G) (hGK : G≤K)
    (haxis : ∀ i,(K^99:ℝ)≤b i)
    (hZ : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/K^(100*(d+2)))
    (hFsize : 8*(Fintype.card X:ℝ)*Fintype.card (GridTuple Z)*Fintype.card C/G≤F.card) :
    let T : ℝ := (Fintype.card C:ℝ)*Fintype.card (GridIndex b)
    let T0 := ⌊T/G⌋₊
    let U := ⌊T/(⌈K^25⌉₊:ℝ)⌋₊
    ∃ g : GridDraw Z b,∃ H : RetainedGrid F g,∃ S : Finset X,
      (Fintype.card X:ℝ)/G≤(S.card:ℝ) ∧
      (∀ x∈S,(GridRowColumns H x).card=T0) ∧
      (∀ x x',x≠x'→(gridMisalignedColumns H x x').card≤d*U) ∧
      (∀ x x',x≠x'→(GridRowColumns H x∩GridRowColumns H x').card≤
        d*U+∑ k : GridIndex b,(gridCommonTupleColumns H x x' k).card) := by
  classical
  let h := d+2
  let a := 8*h
  let R : ℝ := Fintype.card X
  let T : ℝ := (Fintype.card C:ℝ)*Fintype.card (GridIndex b)
  let q := Q/K^(100*h)
  let U0 := T/(⌈K^25⌉₊:ℝ)
  let k := ⌊U0/2⌋₊
  let U := ⌊U0⌋₊
  let T0 := ⌊T/G⌋₊
  have hKp : 0<K := by linarith
  have hTp : 0<T := lt_of_lt_of_le (by positivity) hTlo
  have hTpos : 0<Fintype.card C*Fintype.card (GridIndex b) := by
    dsimp [T] at hTp
    exact_mod_cast hTp
  have hFibre (i : Fin d) : (axisDegree b C i:ℝ)*(b i:ℝ)=T := by
    have he := axisDegree_mul (C:=C) (b:=b) i
    dsimp [T]
    exact_mod_cast (mul_comm _ _).trans he
  have hK' : (32*(8*h):ℝ)+8≤K := by simpa [h] using hK
  obtain ⟨hk,hsize,hone,htwo⟩ := grid_scale_bounds h (by omega) K R T Q G hK'
    (by positivity) hRN hTlo hThi hQ hQK hG hGK (Finset.univ : Finset (Fin d))
    (fun i=>axisDegree b C i) (fun i=>b i)
    (fun i _=>haxis i) (fun i _=>⟨by positivity,hFibre i⟩)
  have hs (i : Fin d) : k+a*(4*axisDegree b C i)≤U+1 := by
    have hh := hsize i (Finset.mem_univ i)
    exact_mod_cast hh
  have hM : 8*R*T/G≤(Fintype.card (GridIndex b):ℝ)*F.card/Fintype.card (GridTuple Z) := by
    have hZp : 0<(Fintype.card (GridTuple Z):ℝ) := by exact_mod_cast Fintype.card_pos
    apply (le_div_iff₀ hZp).mpr
    have he := mul_le_mul_of_nonneg_left hFsize (show 0≤(Fintype.card (GridIndex b):ℝ) by positivity)
    dsimp [R,T]
    convert he using 1; ring
  have hscore := grid_score_from_scale R T G q ((Fintype.card (GridIndex b):ℝ)*F.card/Fintype.card (GridTuple Z))
    (by positivity) hTp.le hG (by unfold q; positivity) a k d h (by omega) hone htwo hM
  have hT0 : (T0:ℝ)≤T/G := Nat.floor_le (by positivity)
  exact grid_trimmed_actual hL F hF a k U T0 q G (by unfold q; positivity) hG hk hR
    hTpos hT0 hZ hs hscore

end GridScale
end SharpSparseBases
