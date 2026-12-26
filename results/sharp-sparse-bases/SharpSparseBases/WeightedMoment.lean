module
public import SharpSparseBases.WeightedOrdinaryPair

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedMarked

theorem intersection_degree_sum {Row Col:Type*} [Fintype Row] [DecidableEq Col]
    (I:Row→Finset Col) (D:Finset Col) (s:ℕ)
    (h:∀c∈D,(Finset.univ.filter (fun x=>c∈I x)).card≤s) :
    ∑ x,((D∩I x).card:ℝ) ≤ D.card*s := by
  classical
  have he (x:Row) : D∩I x=D.filter (fun c=>c∈I x) := by ext c; simp
  simp_rw [he]
  have hf (x:Row) : ((D.filter (fun c=>c∈I x)).card:ℝ)=∑ c∈D,if c∈I x then (1:ℝ) else 0 := by
    rw [←Finset.sum_filter]
    simp
  simp_rw [hf]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _c∈D,(s:ℝ) := by
      apply Finset.sum_le_sum
      intro c hc
      rw [←Finset.sum_filter]
      simpa using (show ((Finset.univ.filter (fun x=>c∈I x)).card:ℝ)≤s by exact_mod_cast h c hc)
    _ = _ := by simp

theorem nuStar_nonneg (N b k T ell:ℕ) : 0≤nuStar N b k T ell := by
  unfold nuStar
  positivity

theorem tauScale_nonneg (N b k T:ℕ) : 0≤tauScale N b k T := by unfold tauScale; positivity

theorem specialA_nonneg {N:ℕ} (b k T ell:ℕ) (Ic J:Finset (Fin N)) :
    0≤specialA b k T ell Ic J := by unfold specialA tauScale; positivity

theorem specialF_nonneg {N:ℕ} (b k ell:ℕ) (Ic Jc:Finset (Fin N)) :
    0≤specialF b k ell Ic Jc := by unfold specialF; positivity

theorem specialA_le_tau {N b k T ell:ℕ} (he:0<ell) (Ic J:Finset (Fin N))
    (hIc:Ic.card≤ell) : specialA b k T ell Ic J≤tauScale N b k T := by
  unfold specialA
  apply (div_le_iff₀ (by positivity)).mpr
  apply mul_le_mul_of_nonneg_left _ (tauScale_nonneg _ _ _ _)
  exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans hIc

theorem common_first_mean {N b k T ell:ℕ} (hN:0<N) (hk:0<k)
    (I Ic:Finset (Fin N)) (hI:I.card=T) (hc:Ic.card≤ell) :
    average (fun Y:Sample N b=>Zrow k I Ic Y)≤nuStar N b k T ell := by
  rw [Zrow_average hN I Ic]
  unfold nuStar
  rw [hI]
  gcongr

theorem average_add {Ω:Type*} [Fintype Ω] (f g:Ω→ℝ) :
    average (fun x=>f x+g x)=average f+average g := by
  unfold average
  rw [Finset.sum_add_distrib]
  ring

theorem common_pair_nonordinary {N b k T ell:ℕ} (hN:0<N) (hk:0<k)
    (I Ic J Jc:Finset (Fin N))
    (hI:I.card=T) (hJ:J.card=T) (hIc:Ic.card≤ell) (hJc:Jc.card≤ell)
    (hc:Ic⊆I) (hd:Jc⊆J) :
    average (fun Y:Sample N b=>Zrow k I Ic Y*Zrow k J Jc Y) ≤
      nuStar N b k T ell*k*Real.exp (2*Real.sqrt ((k:ℝ)*b*((T:ℝ)/N))) := by
  let C:=nuStar N b k T ell*k*Real.exp (2*Real.sqrt ((k:ℝ)*b*((T:ℝ)/N)))
  have hsingle (A Ac:Finset (Fin N)) (hA:A.card=T) (hAc:Ac.card≤ell) (hsub:Ac⊆A) :
      average (fun Y:Sample N b=>(Zrow k A Ac Y)^2)≤C := by
    refine (repeated_row_second_moment hN hsub).trans ?_
    rw [hA]
    have hn:=common_first_mean (b:=b) hN hk A Ac hA hAc
    have h1:=overlapSum_exp b k (show 0≤(T:ℝ)/N by positivity)
    have hn' : 0≤average (fun Y:Sample N b=>Zrow k A Ac Y) := by
      unfold average
      exact div_nonneg (Finset.sum_nonneg fun Y _=>Zrow_nonneg A Ac Y) (by positivity)
    unfold C
    exact mul_le_mul (mul_le_mul_of_nonneg_right hn (by positivity)) h1
      (by unfold overlapSum; positivity : 0≤overlapSum b k ((T:ℝ)/N))
      (mul_nonneg (nuStar_nonneg _ _ _ _ _) (by positivity))
  have h := average_mono
    (fun Y:Sample N b=>2*(Zrow k I Ic Y*Zrow k J Jc Y))
    (fun Y:Sample N b=>(Zrow k I Ic Y)^2+(Zrow k J Jc Y)^2)
    (fun Y=>by nlinarith [sq_nonneg (Zrow k I Ic Y-Zrow k J Jc Y)])
  rw [average_mul_const,average_add] at h
  linarith [hsingle I Ic hI hIc hc,hsingle J Jc hJ hJc hd]

theorem specialA_sum_left {Row:Type*} [Fintype Row] {N b k T ell r:ℕ}
    (he:0<ell) (I Ic:Row→Finset (Fin N)) (x:Row)
    (hIc:(Ic x).card≤ell)
    (hdeg:∀c,(Finset.univ.filter (fun y=>c∈I y)).card≤r*ell) :
    ∑ y,specialA b k T ell (Ic x) (I y)≤tauScale N b k T*(r:ℝ)*ell := by
  classical
  unfold specialA
  simp_rw [mul_div_assoc,←Finset.mul_sum,←Finset.sum_div]
  have hh := intersection_degree_sum I (Ic x) (r*ell) (fun c _=>hdeg c)
  have hh' : (∑ y,(((Ic x)∩I y).card:ℝ))/ell≤(r:ℝ)*ell := by
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast at hh
    calc
      _ ≤ (Ic x).card*(r:ℝ)*ell := by linarith
      _ ≤ (ell:ℝ)*(r:ℝ)*ell := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hIc) (by positivity)) (by positivity)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hh' (tauScale_nonneg N b k T)).trans_eq (by ring)

theorem specialA_sum_right {Row:Type*} [Fintype Row] {N b k T ell:ℕ}
    (he:0<ell) (I Ic:Row→Finset (Fin N)) (x:Row)
    (hI:(I x).card=T)
    (hdeg:∀c,(Finset.univ.filter (fun y=>c∈Ic y)).card≤ell) :
    ∑ y,specialA b k T ell (Ic y) (I x)≤tauScale N b k T*T := by
  classical
  unfold specialA
  simp_rw [Finset.inter_comm (Ic _) (I x),mul_div_assoc,←Finset.mul_sum,←Finset.sum_div]
  have hh := intersection_degree_sum Ic (I x) ell (fun c _=>hdeg c)
  rw [hI] at hh
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hh) (tauScale_nonneg _ _ _ _)

theorem specialF_sum {Row:Type*} [Fintype Row] {N b k ell:ℕ}
    (he:0<ell) (Ic:Row→Finset (Fin N)) (x:Row)
    (hIc:(Ic x).card≤ell)
    (hdeg:∀c,(Finset.univ.filter (fun y=>c∈Ic y)).card≤ell) :
    ∑ y,specialF b k ell (Ic x) (Ic y)≤(N:ℝ)/(b-k+1:ℕ) := by
  classical
  unfold specialF
  simp_rw [mul_div_assoc,←Finset.mul_sum,←Finset.sum_div]
  let B:ℝ := (b-k+1:ℕ)
  change (N:ℝ)*((∑ y,(((Ic x)∩Ic y).card:ℝ))/(B*(ell:ℝ)^2))≤(N:ℝ)/B
  have hb:0<B := by positivity
  have h := intersection_degree_sum Ic (Ic x) ell (fun c _=>hdeg c)
  have h' : (∑ y,(((Ic x)∩Ic y).card:ℝ))≤(ell:ℝ)^2 := by
    refine h.trans ?_
    rw [pow_two]
    gcongr
  calc
    _ ≤ (N:ℝ)*((ell:ℝ)^2/(B*(ell:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h' (by positivity)) (by positivity)
    _ = _ := by field_simp [hb.ne',show (ell:ℝ)≠0 by positivity]


/-- Full finite form of the marked-witness moment lemma, with explicit
ordinary overlap error and repeated/exceptional-row debit. -/
theorem marked_second_moment {Row:Type*} [Fintype Row] [DecidableEq Row]
    {N b k T ell r S:ℕ} (hN:0<N) (hk:0<k) (hkb:k≤b) (hT:0<T) (he:0<ell)
    (I Ic:Row→Finset (Fin N)) (Bad:Row→Finset Row)
    (hI:∀x,(I x).card=T) (hIc:∀x,(Ic x).card≤ell) (hsub:∀x,Ic x⊆I x)
    (hdeg:∀c,(Finset.univ.filter (fun y=>c∈I y)).card≤r*ell)
    (hmark:∀c,(Finset.univ.filter (fun y=>c∈Ic y)).card≤ell)
    (hbad:∀x,(Bad x).card≤S+1) (delta:ℝ) (hd:0≤delta)
    (hinter:∀x y,y∉Bad x→((I x∩I y).card:ℝ)≤T*delta) :
    average (fun Y:Sample N b=>(Zmark k I Ic Y)^2) ≤
    let R := (Fintype.card Row:ℝ)
    let nu := nuStar N b k T ell
    let tau := tauScale N b k T
    let D := (N:ℝ)/(b-k+1:ℕ)+k*tau*r*ell+(k+k^2*tau)*tau*T
    R*nu^2*Real.exp ((k:ℝ)^2*tau*delta)*(R+D)+
      R*(S+1:ℕ)*nu*k*Real.exp (2*Real.sqrt ((k:ℝ)*b*((T:ℝ)/N))) := by
  classical
  let R := (Fintype.card Row:ℝ)
  let nu := nuStar N b k T ell
  let tau := tauScale N b k T
  let A (x y:Row) := specialA b k T ell (Ic x) (I y)
  let C (x y:Row) := specialA b k T ell (Ic y) (I x)
  let F (x y:Row) := specialF b k ell (Ic x) (Ic y)
  let X := nu^2*Real.exp ((k:ℝ)^2*tau*delta)
  let Y := nu*k*Real.exp (2*Real.sqrt ((k:ℝ)*b*((T:ℝ)/N)))
  let D := (N:ℝ)/(b-k+1:ℕ)+k*tau*r*ell+(k+k^2*tau)*tau*T
  have hA : ∀x y,0≤A x y := fun _ _=>specialA_nonneg _ _ _ _ _ _
  have hC : ∀x y,0≤C x y := fun _ _=>specialA_nonneg _ _ _ _ _ _
  have hF : ∀x y,0≤F x y := fun _ _=>specialF_nonneg _ _ _ _ _
  have htau : 0≤tau := tauScale_nonneg _ _ _ _
  have hX : 0≤X := by unfold X; positivity
  have hY : 0≤Y := by unfold Y nu nuStar; positivity
  let q (x y:Row) := F x y+(1+k*A x y)*(1+k*C x y)
  have hq : ∀x y,0≤q x y := by
    intro x y
    unfold q
    exact add_nonneg (hF x y) (mul_nonneg (by nlinarith [mul_nonneg (Nat.cast_nonneg k) (hA x y)]) (by nlinarith [mul_nonneg (Nat.cast_nonneg k) (hC x y)]))
  have hsplit : average (fun Y':Sample N b=>(Zmark k I Ic Y')^2)=
      ∑ x,∑ y,average (fun Y':Sample N b=>Zrow k (I x) (Ic x) Y'*Zrow k (I y) (Ic y) Y') := by
    unfold Zmark
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    simp_rw [average_sum]
    simp_rw [mul_comm]
  rw [hsplit]
  have hp (x y:Row) : average (fun Y':Sample N b=>Zrow k (I x) (Ic x) Y'*Zrow k (I y) (Ic y) Y') ≤
      X*q x y+(if y∈Bad x then Y else 0) := by
    by_cases hy:y∈Bad x
    · simp only [ite_eq_left hy]
      exact (common_pair_nonordinary hN hk (I x) (Ic x) (I y) (Ic y)
        (hI x) (hI y) (hIc x) (hIc y) (hsub x) (hsub y)).trans
          (le_add_of_nonneg_left (mul_nonneg hX (hq x y)))
    · simp only [ite_eq_right hy,add_zero]
      exact ordinary_pair_bound hN hk hkb hT he (I x) (Ic x) (I y) (Ic y)
        (hI x) (hI y) (hIc x) (hIc y) delta hd (hinter x y hy)
  have hqsum (x:Row) : ∑ y,q x y≤R+D := by
    have hAs := specialA_sum_left (b:=b) (k:=k) (T:=T) he I Ic x (hIc x) hdeg
    have hCs := specialA_sum_right (b:=b) (k:=k) he I Ic x (hI x) hmark
    have hFs := specialF_sum (b:=b) (k:=k) he Ic x (hIc x) hmark
    have hAC : ∑ y,A x y*C x y≤tau*(∑ y,C x y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _=>mul_le_mul_of_nonneg_right (specialA_le_tau he _ _ (hIc x)) (hC x y)
    have hAC' := hAC.trans (mul_le_mul_of_nonneg_left hCs htau)
    change (∑ y,A x y)≤tau*r*ell at hAs
    change (∑ y,C x y)≤tau*T at hCs
    change (∑ y,F x y)≤(N:ℝ)/(b-k+1:ℕ) at hFs
    have heq : (∑ y,q x y)=R+(∑ y,F x y)+k*(∑ y,A x y)+k*(∑ y,C x y)+k^2*(∑ y,A x y*C x y) := by
      have hpoint (y:Row) : q x y=1+F x y+k*A x y+k*C x y+k^2*(A x y*C x y) := by unfold q; ring
      simp_rw [hpoint,Finset.sum_add_distrib,←Finset.mul_sum]
      simp [R]
    rw [heq]
    have h1:=mul_le_mul_of_nonneg_left hAs (Nat.cast_nonneg k)
    have h2:=mul_le_mul_of_nonneg_left hCs (Nat.cast_nonneg k)
    have h3:=mul_le_mul_of_nonneg_left hAC' (sq_nonneg (k:ℝ))
    unfold D
    linarith
  have hrow (x:Row) : ∑ y,average (fun Y':Sample N b=>Zrow k (I x) (Ic x) Y'*Zrow k (I y) (Ic y) Y') ≤
      X*(R+D)+(S+1:ℕ)*Y := by
    refine (Finset.sum_le_sum (fun y _=>hp x y)).trans ?_
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter]
    have hcard : Finset.univ.filter (fun y=>y∈Bad x)=Bad x := by ext y; simp
    rw [hcard,Finset.sum_const,nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hqsum x) hX)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hbad x) hY)
  calc
    _ ≤ ∑ _x:Row,(X*(R+D)+(S+1:ℕ)*Y) := Finset.sum_le_sum fun x _=>hrow x
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      change R*(X*(R+D)+(S+1:ℕ)*Y)=_
      unfold X Y
      ring

end SharpSparseBases.WeightedMarked
