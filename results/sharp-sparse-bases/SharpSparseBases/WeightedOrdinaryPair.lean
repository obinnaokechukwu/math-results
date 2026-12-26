module
public import SharpSparseBases.WeightedOrdering

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedMarked

theorem two_distinguished_scalar_bound {U V:Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {k:ℕ} (hU:Fintype.card U=k) (hV:Fintype.card V=k)
    (u0:U) (v0:V) (w:U×V→ℝ) (hw:∀e,0≤w e) (o A C:ℝ)
    (ho:0≤o) (hA:0≤A) (hC:0≤C)
    (hord:∀u v,u≠u0→v≠v0→w (u,v)≤o)
    (hleft:∀v,v≠v0→w (u0,v)≤A)
    (hright:∀u,u≠u0→w (u,v0)≤C) :
    (∑ D:Finset V,∑ m:↥D ↪ U,∏ v:↥D,w (m v,v.val)) ≤
      Real.exp ((k:ℝ)^2*o)*(w (u0,v0)+(1+k*A)*(1+k*C)) := by
  classical
  let O := (Finset.univ:Finset (U×V)).filter (fun p=>p.1≠u0 ∧ p.2≠v0)
  let L := (Finset.univ:Finset (U×V)).filter (fun p=>p.1=u0 ∧ p.2≠v0)
  let R := (Finset.univ:Finset (U×V)).filter (fun p=>p.1≠u0 ∧ p.2=v0)
  have hO : (∏ e∈O,(1+w e))≤Real.exp ((k:ℝ)^2*o) := by
    have hcard : O.card≤k^2 := by
      simpa [Fintype.card_prod,hU,hV,pow_two] using (Finset.card_le_univ O)
    calc
      _ ≤ ∏ e∈O,Real.exp o := by
        apply Finset.prod_le_prod₀ (fun e _=>by linarith [hw e])
        intro e he
        have hh := (Finset.mem_filter.mp he).2
        exact (add_le_add_right (hord _ _ hh.1 hh.2) 1).trans (by simpa [add_comm] using Real.add_one_le_exp o)
      _ = Real.exp ((O.card:ℝ)*o) := by simp [←Real.exp_natCast_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ho)
  have hLcard : L.card≤k := by
    rw [←hV]
    have hh : Set.InjOn Prod.snd (↑L:Set (U×V)) := by
      intro p hp q hq h
      exact Prod.ext (((Finset.mem_filter.mp hp).2.1).trans ((Finset.mem_filter.mp hq).2.1).symm) h
    rw [←Finset.card_image_of_injOn hh]
    exact Finset.card_le_univ _
  have hRcard : R.card≤k := by
    rw [←hU]
    have hh : Set.InjOn Prod.fst (↑R:Set (U×V)) := by
      intro p hp q hq h
      exact Prod.ext h (((Finset.mem_filter.mp hp).2.2).trans ((Finset.mem_filter.mp hq).2.2).symm)
    rw [←Finset.card_image_of_injOn hh]
    exact Finset.card_le_univ _
  have hL : ∑ e∈L,w e≤(k:ℝ)*A := by
    calc
      _ ≤ ∑ _e∈L,A := by
        apply Finset.sum_le_sum
        intro e he
        have hh := (Finset.mem_filter.mp he).2
        have hp:e=(u0,e.2) := Prod.ext hh.1 rfl
        rw [hp]
        exact hleft _ hh.2
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hLcard) hA
  have hR : ∑ e∈R,w e≤(k:ℝ)*C := by
    calc
      _ ≤ ∑ _e∈R,C := by
        apply Finset.sum_le_sum
        intro e he
        have hh := (Finset.mem_filter.mp he).2
        have hp:e=(e.1,v0) := Prod.ext rfl hh.2
        rw [hp]
        exact hright _ hh.1
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hRcard) hC
  refine (two_distinguished_matching_bound u0 v0 w hw).trans ?_
  change (∏ e∈O,(1+w e))*(w (u0,v0)+(1+∑ e∈L,w e)*(1+∑ e∈R,w e))≤_
  apply mul_le_mul hO
  · apply add_le_add_right
    exact mul_le_mul (add_le_add_right hL _) (add_le_add_right hR _)
      (by have h:=Finset.sum_nonneg (fun e (_:e∈R)=>hw e); linarith) (by positivity)
  · have h1:=Finset.sum_nonneg (fun e (_:e∈L)=>hw e)
    have h2:=Finset.sum_nonneg (fun e (_:e∈R)=>hw e)
    exact add_nonneg (hw _) (mul_nonneg (by linarith) (by linarith))
  · exact Real.exp_nonneg _

noncomputable def nuStar (N b k T ell:ℕ) : ℝ :=
  (k:ℝ)*b.choose k*((ell:ℝ)/N)*((T:ℝ)/N)^(k-1)

noncomputable def tauScale (N b k T:ℕ) : ℝ := (N:ℝ)/((b-k+1:ℕ)*T)
noncomputable def specialA {N:ℕ} (b k T ell:ℕ) (Ic J:Finset (Fin N)) : ℝ :=
  tauScale N b k T*((Ic∩J).card:ℝ)/ell
noncomputable def specialF {N:ℕ} (b k ell:ℕ) (Ic Jc:Finset (Fin N)) : ℝ :=
  N*((Ic∩Jc).card:ℝ)/((b-k+1:ℕ)*(ell:ℝ)^2)

/-- Exact ordinary row-pair estimate from the actual physical sample and the
actual overlap law, including the both-marked collision weight. -/
theorem ordinary_pair_bound {N b k T ell:ℕ} (hN:0<N) (hk:0<k) (hkb:k≤b)
    (hT:0<T) (he:0<ell) (I Ic J Jc:Finset (Fin N))
    (hI:I.card=T) (hJ:J.card=T)
    (hIc:Ic.card≤ell) (hJc:Jc.card≤ell)
    (delta:ℝ) (hd:0≤delta) (hinter:((I∩J).card:ℝ)≤T*delta) :
    average (fun Y:Sample N b=>Zrow k I Ic Y*Zrow k J Jc Y) ≤
      (nuStar N b k T ell)^2 *
      Real.exp ((k:ℝ)^2*tauScale N b k T*delta) *
      (specialF b k ell Ic Jc + (1+k*specialA b k T ell Ic J)*(1+k*specialA b k T ell Jc I)) := by
  classical
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let k := l+1
  let U := Option (Fin l)
  let a : U→ℝ := fun i=>i.elim (ell:ℝ) (fun _=>T)
  let S : U→Finset (Fin N) := slotSets I Ic
  let R : U→Finset (Fin N) := slotSets J Jc
  let B : ℝ := (b-k+1:ℕ)
  let w : U×U→ℝ := fun e=>referenceWeight S R a a B e.1 e.2
  have ha : ∀i,0<a i := by intro i; cases i <;> simp [a] <;> positivity
  have hS : ∀i,(S i).card≤a i := by
    intro i
    cases i <;> simp [S,slotSets,a,hI] ; exact_mod_cast hIc
  have hR : ∀i,(R i).card≤a i := by
    intro i
    cases i <;> simp [R,slotSets,a,hJ] ; exact_mod_cast hJc
  have hU:Fintype.card U=k := by simp [U,k]
  have hw : ∀ e,0≤w e := fun e=>referenceWeight_nonneg S R a a B e.1 e.2
    (ha e.1).le (ha e.2).le (by positivity)
  have hO : ∀ i j:U,i≠none→j≠none→w (i,j)≤tauScale N b k T*delta := by
    intro i j hi hj
    cases i <;> cases j <;> simp_all [w,S,R,slotSets,a,referenceWeight,B,tauScale]
    have hN' : 0<(N:ℝ) := by positivity
    have hB' : 0<B := by positivity
    have ht : 0<(T:ℝ) := by positivity
    have hBcast : (↑(b-k):ℝ)+1=B := by simp [B]
    rw [hBcast]
    change (N:ℝ)*((I∩J).card:ℝ)/(B*T*T) ≤ (N:ℝ)/(B*T)*delta
    apply (div_le_iff₀ (by positivity : 0<B*(T:ℝ)*T)).mpr
    calc
      N*((I∩J).card:ℝ) ≤ N*(T*delta) := mul_le_mul_of_nonneg_left hinter hN'.le
      _ = _ := by field_simp [hB'.ne',ht.ne']
  have hA : ∀j:U,j≠none→w (none,j)≤specialA b k T ell Ic J := by
    intro j hj
    cases j
    · contradiction
    · unfold w referenceWeight specialA tauScale S R a slotSets B
      simp only [Option.elim_none,Option.elim_some]
      have ht : (T:ℝ)≠0 := by positivity
      have hb : (↑(b-k+1):ℝ)≠0 := by positivity
      have he' : (ell:ℝ)≠0 := by positivity
      apply le_of_eq
      field_simp [ht,hb,he']
  have hC : ∀i:U,i≠none→w (i,none)≤specialA b k T ell Jc I := by
    intro i hi
    cases i
    · contradiction
    · unfold w referenceWeight specialA tauScale S R a slotSets B
      simp only [Option.elim_none,Option.elim_some,Finset.inter_comm I Jc]
      have ht : (T:ℝ)≠0 := by positivity
      have hb : (↑(b-k+1):ℝ)≠0 := by positivity
      have he' : (ell:ℝ)≠0 := by positivity
      apply le_of_eq
      field_simp [ht,hb,he']
  have hF : w (none,none)=specialF b k ell Ic Jc := by
    unfold w referenceWeight specialF S R a slotSets B
    simp only [Option.elim_none,pow_two,mul_assoc]
  have hpoly := two_distinguished_scalar_bound hU hU none none w hw (tauScale N b k T*delta)
    (specialA b k T ell Ic J) (specialA b k T ell Jc I)
    (by unfold tauScale; positivity) (by unfold specialA tauScale; positivity)
    (by unfold specialA tauScale; positivity) hO hA hC
  rw [hF,←mul_assoc] at hpoly
  have href : ∏ i:U,a i/N = ((ell:ℝ)/N)*((T:ℝ)/N)^l := by
    simp [U,a,Fintype.prod_option]
    rw [div_pow,pow_succ]
    ring
  have hcommon (f:U ↪ Fin b) := average_fixed_injection_matching hN hU hU hkb f S R a a ha ha hS hR
  have hpair (f:U ↪ Fin b) :
      average (fun g:U ↪ Fin b=>average (fun Y:Sample N b=>indicator ((∀i,Y (f i)∈S i) ∧ ∀j,Y (g j)∈R j))) ≤
      (((ell:ℝ)/N)*((T:ℝ)/N)^l)^2 *
      (Real.exp ((k:ℝ)^2*tauScale N b k T*delta)*
        (specialF b k ell Ic Jc+(1+k*specialA b k T ell Ic J)*(1+k*specialA b k T ell Jc I))) := by
    refine (hcommon f).trans ?_
    rw [href,←pow_two]
    exact mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
  have havg := average_mono _ _ hpair
  have hcard : (Fintype.card (U ↪ Fin b):ℝ) ≠ 0 := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,hU]
    exact_mod_cast (Nat.descFactorial_pos.mpr hkb).ne'
  have hconst (c:ℝ) : average (fun _f:U↪Fin b=>c)=c := by
    unfold average
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    field_simp
  rw [hconst] at havg
  change average (fun f:Option (Fin l) ↪ Fin b=>average (fun g:Option (Fin l) ↪ Fin b=>
    average (fun Y:Sample N b=>indicator ((∀i,Y (f i)∈slotSets I Ic i) ∧ ∀j,Y (g j)∈slotSets J Jc j)))) ≤ _ at havg
  rw [ordered_average_pair hkb] at havg
  have hchoose : 0<((k:ℕ)*(b.choose k):ℝ) := by
    have h:=Nat.choose_pos hkb
    positivity
  have h := (div_le_iff₀ (pow_pos hchoose 2)).mp havg
  refine h.trans_eq ?_
  change _ = (nuStar N b k T ell)^2 * Real.exp ((k:ℝ)^2*tauScale N b k T*delta) *
    (specialF b k ell Ic Jc+(1+k*specialA b k T ell Ic J)*(1+k*specialA b k T ell Jc I))
  unfold nuStar
  have hkl:k-1=l := by omega
  rw [hkl]
  ring

end SharpSparseBases.WeightedMarked
