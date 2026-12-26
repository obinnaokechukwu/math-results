module
public import SharpSparseBases.WeightedMoment
public import SharpSparseBases.WeightedGreedy

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedGreedy
open WeightedMarked

variable {Row C:Type*} [Fintype Row] [DecidableEq Row] [Fintype C] [DecidableEq C]

omit [DecidableEq Row] in
theorem mean_K_positive {N b k g:ℕ} (hN:0<N) (hk:0<k) (hg:0<g)
    (I:Row→Finset (Fin N)) (marks:Row→Fin N→Finset C)
    (hm:∀x y,y∈I x→g≤(marks x y).card)
    (hA:0<average (fun Y:Sample N b=>Jprime g k I marks Y)) :
    0<average (fun Y:Sample N b=>K k I marks Y) := by
  classical
  let _ : Nonempty (Fin N):=⟨⟨0,hN⟩⟩
  obtain ⟨Y,hY⟩ := exists_score_ge_average (fun Y:Sample N b=>Jprime g k I marks Y)
  have hJ : 0<Jprime g k I marks Y := hA.trans_le hY
  have hmass := penalty_total_mass (k:=k) I marks Y (Finset.univ:Finset C) hm (ε:=1/2)
    (by norm_num) (by
      intro x
      have hzero : rowCover (I x) (marks x) Y \ (Finset.univ:Finset C)=∅ := by ext c; simp
      rw [hzero,Finset.card_empty,Nat.cast_zero]
      have hp : 0< (1-(1/2:ℝ)) := by norm_num
      positivity)
  have hsum : 0<∑ c,Z k I marks Y c := lt_of_lt_of_le (mul_pos (by norm_num : 0<(1/2:ℝ)) hJ) hmass
  have hK : 0<K k I marks Y := by
    unfold K
    by_contra! hh
    have hzero (c:C) : Z k I marks Y c=0 := by
      have h := Finset.single_le_sum (f:=fun c=> (Z k I marks Y c)^2)
        (fun c _=>sq_nonneg _) (Finset.mem_univ c)
      nlinarith [sq_nonneg (Z k I marks Y c)]
    simp_rw [hzero,Finset.sum_const_zero] at hsum
    exact (lt_irrefl _ hsum)
  unfold average
  have htotal : 0<∑ ω:Sample N b,K k I marks ω := hK.trans_le
    (Finset.single_le_sum (fun ω _=>K_nonneg I marks ω) (Finset.mem_univ Y))
  exact div_pos htotal (by exact_mod_cast Fintype.card_pos)

theorem marked_greedy_finite {N b k g ell T:ℕ} (hN:0<N) (hk:2≤k) (hkb:k≤b)
    (hT:0<T) (hg:0<g) (he:0<ell)
    (hR:0<Fintype.card Row) (hC:0<Fintype.card C)
    (I:Row→Finset (Fin N)) (marks:Row→Fin N→Finset C)
    (hcard:∀x,(I x).card=T)
    (hm:∀x y,y∈I x→g≤(marks x y).card ∧ (marks x y).card≤2*g)
    (hdeg:∀x c,(markColumns (I x) (marks x) c).card≤ell)
    (ε q:ℝ) (hε0:0<ε) (hε1:ε<1) (hq:0<q)
    (hpen:(k.choose 2:ℝ)*(2*g*ell:ℕ)/T≤1/2)
    (hmoment:∀c,average (fun Y:Sample N b=>(Z k I marks Y c)^2)≤
      q*((Fintype.card Row:ℝ)*nuStar N b k T ell)^2) :
    ∃ Y:Sample N b,∃ rows:Finset Row,
      (rows.card:ℝ)*((1-ε)*(g:ℝ)*k)≤(coveredRows (fun x=>rowCover (I x) (marks x) Y) rows).card ∧
      ε^2*((g:ℝ)*T/ell)^2/(4*q*(Fintype.card C:ℝ))≤
        (coveredRows (fun x=>rowCover (I x) (marks x) Y) rows).card := by
  classical
  let ν:=nuStar N b k T ell
  let μ:ℝ:=(Fintype.card Row:ℝ)*ν
  let A:=average (fun Y:Sample N b=>Jprime g k I marks Y)
  let B:=average (fun Y:Sample N b=>K k I marks Y)
  have hν:0<ν := by
    have hchoose:=Nat.choose_pos hkb
    unfold ν nuStar
    positivity
  have hμ:0<μ := by unfold μ; positivity
  have hbase : (g:ℝ)*k*(Fintype.card Row:ℝ)*(b.choose k:ℝ)*((T:ℝ)/N)^k =
      (g:ℝ)*T/ell*μ := by
    unfold μ ν nuStar
    have hk':k=k-1+1 := by omega
    conv_lhs => rw [hk',pow_succ]
    rw [Nat.sub_add_cancel (by omega : 1≤k)]
    field_simp [show (N:ℝ)≠0 by positivity,show (ell:ℝ)≠0 by positivity]
  have hlower : ((g:ℝ)*T/ell*μ)/2≤A := by
    have h := Jprime_average_lower (b:=b) hN hk hT I marks hcard
      (fun x y hy=>(hm x y hy).2) hdeg
    rw [hbase] at h
    exact (show ((g:ℝ)*T/ell*μ)/2≤(g:ℝ)*T/ell*μ*
      (1-(k.choose 2:ℝ)*(2*g*ell:ℕ)/T) by
        nlinarith [mul_nonneg (show 0≤(g:ℝ)*T/ell*μ by positivity)
          (show 0≤1/2-(k.choose 2:ℝ)*(2*g*ell:ℕ)/T by linarith)]).trans h
  have hA:0<A := lt_of_lt_of_le (by positivity) hlower
  have hB:0<B := mean_K_positive hN (by omega) hg I marks (fun x y hy=>(hm x y hy).1) hA
  have hupper:B≤q*(Fintype.card C:ℝ)*μ^2 := by
    unfold B K
    rw [average_sum]
    calc
      _ ≤ ∑ _c:C,q*μ^2 := Finset.sum_le_sum (fun c _=>hmoment c)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  obtain ⟨Y,rows,hrows,hcov⟩:=greedy_score_outcome hN hg (by omega) I marks
    (fun x y hy=>(hm x y hy).1) hε0 hε1 hA hB
  refine ⟨Y,rows,hrows,?_⟩
  refine (show ε^2*((g:ℝ)*T/ell)^2/(4*q*(Fintype.card C:ℝ))≤ ε^2*A^2/B from ?_).trans hcov
  have hnum : (((g:ℝ)*T/ell*μ)/2)^2≤A^2 := pow_le_pow_left₀ (by positivity) hlower 2
  have hden : 0<q*(Fintype.card C:ℝ)*μ^2 := by positivity
  calc
    _ = ε^2*(((g:ℝ)*T/ell*μ)/2)^2/(q*(Fintype.card C:ℝ)*μ^2) := by
      field_simp [hμ.ne']; ring
    _ ≤ ε^2*(((g:ℝ)*T/ell*μ)/2)^2/B :=
      div_le_div_of_nonneg_left (by positivity) hB hupper
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (sq_nonneg _)) hB.le

end SharpSparseBases.WeightedGreedy
