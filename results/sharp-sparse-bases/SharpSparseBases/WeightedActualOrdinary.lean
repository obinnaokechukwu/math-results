module
public import SharpSparseBases.WeightedOrdinaryEnvelope
public import SharpSparseBases.WeightedGridBridge

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic.Parameters
open WeightedMarked WeightedGreedy
variable {d N:ℕ} (P:Parameters d)
variable {X C:Type} {Z:Fin d→Type}
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  [∀i,DecidableEq (Z i)]

/-- Actual row/last samples from an ordinary retained grid. The finite
moment bound is specialized to the precise source parameter ledger. -/
theorem actual_ordinary_greedy (ε:ℝ) (n:ℕ) (hε:0<ε) (hε':ε<1)
    {R0:ℕ→ℝ} (he:P.OrdinaryEnvelope R0 ε n)
    (hRN:0<R0 n) (hP:0<P.loss n) (hN:0<N) (hNval:(N:ℝ)=P.N n)
    {E:C→Finset (GridCell X (Fin N) Z)} (hL:PartialGridLatin E)
    {F:Finset (GridCell X (Fin N) Z)} (hF:F⊆MarkedCells E)
    {g:GridDraw Z (fun i=>P.b i.castSucc n)}
    (G:RetainedGrid F g) (S:Finset X)
    (hr:(Fintype.card C:ℝ)=P.r n) (hr0:0<Fintype.card C)
    (hS:R0 n≤(S.card:ℝ)) (hclass:F⊆dyadicClass E (P.v n))
    (htrim:∀x∈S,(GridRowColumns G x).card=P.T0 n)
    (Bad:↥S→Finset ↥S) (hbad:∀x,(Bad x).card≤P.exceptional ε n+1)
    (hinter:∀x y,y∉Bad x→((GridRowColumns G x.val∩GridRowColumns G y.val).card:ℝ)≤P.T0 n*P.delta ε n) :
    ∃ Y:Sample N (P.b (Fin.last d) n),∃ rows:Finset ↥S,
      let U := coveredRows (fun x=>rowCover (GridRowColumns G x.val) (retainedRowMarks E G x.val) Y) rows
      0<U.card ∧
      (rows.card:ℝ)*((1-ε)*P.g n*(P.k ε n:ℝ))≤U.card ∧
      ε^2*P.r n/(32*(P.loss n)^2)≤U.card := by
  classical
  let b := P.b (Fin.last d) n
  let k := P.k ε n
  let r := Fintype.card C
  let T := P.T0 n
  let ell : ℕ := ∏ i:Fin d,P.b i.castSucc n
  let gn : ℕ := 2^P.v n
  let I : ↥S→Finset (Fin N) := fun x=>GridRowColumns G x.val
  let M : ↥S→Fin N→Finset C := fun x=>retainedRowMarks E G x.val
  have hell:(ell:ℝ)=P.ell n := by unfold ell;rw [Nat.cast_prod];rfl
  have hgn:(gn:ℝ)=P.g n := by unfold gn Parameters.g;push_cast;rfl
  have hcard : 0<Fintype.card (↥S) := by rw [Fintype.card_coe];exact_mod_cast hRN.trans_le hS
  obtain ⟨hk,hkb,hT,he,hm,hq,hpen,hcov⟩ := he
  have heNat:0<ell := by exact_mod_cast (hell ▸ he)
  obtain ⟨hmrange,hmdeg,hdeg,hmcolumn⟩ := retainedRowMarks_degrees hL hF G S (P.v n) hclass
  let R1 : ℕ→ℝ := fun _=>S.card
  have hratio : P.momentRatio R1 ε n≤2 :=
    (P.momentRatio_mono ε n hRN hS hm (by rw [←hNval];positivity) (by rw [←hr];positivity)).trans hq
  have hI:∀x,(I x).card=T := fun x=>htrim x.val x.prop
  have hpen' : (k.choose 2:ℝ)*(2*gn*ell:ℕ)/T≤1/2 := by
    push_cast
    rw [hgn,hell]
    simpa [mul_assoc] using hpen
  have hmu : P.mu R1 ε n=(Fintype.card (↥S):ℝ)*nuStar N b k T ell := by
    unfold mu R1 nuStar
    rw [Fintype.card_coe,hell,hNval]
    ring
  have hν : 0<nuStar N b k T ell := by
    unfold nuStar
    have hc := Nat.choose_pos hkb
    positivity
  have hR : 0<(Fintype.card (↥S):ℝ) := by exact_mod_cast hcard
  have hmoment (c:C) : average (fun Y:Sample N b=>(WeightedGreedy.Z k I M Y c)^2)≤
      2*((Fintype.card (↥S):ℝ)*nuStar N b k T ell)^2 := by
    unfold WeightedGreedy.Z
    have hh:=marked_second_moment (b:=b) (k:=k) (r:=r) (ell:=ell) (T:=T)
      hN (by omega) hkb hT heNat I (fun x=>markColumns (I x) (M x) c) Bad hI (fun x=>hmdeg x c)
      (fun x=>Finset.filter_subset _ _) hdeg (hmcolumn c) hbad (P.delta ε n)
      (by unfold delta; rw [←hNval]; positivity) hinter
    refine hh.trans ?_
    have htau:tauScale N b k T=P.tau ε n := by unfold tauScale tau B;rw [hNval]
    have hD : (N:ℝ)/(b-k+1:ℕ)+k*tauScale N b k T*r*ell+
        (k+k^2*tauScale N b k T)*tauScale N b k T*T=P.ordinaryError ε n := by
      unfold ordinaryError B
      rw [hNval,htau,hr,hell]
    have hhit : (b:ℝ)*((T:ℝ)/N)=P.hits n := by unfold hits;rw [hNval];ring
    dsimp only
    rw [hD,htau]
    have hbadexpr : ((P.exceptional ε n+1:ℕ):ℝ)*(k:ℝ)*Real.exp (2*Real.sqrt ((k:ℝ)*b*((T:ℝ)/N)))=P.badDebit ε n := by
      unfold badDebit
      rw [Nat.cast_add,Nat.cast_one,show (k:ℝ)*b*((T:ℝ)/N)=(k:ℝ)*P.hits n by rw [←hhit];ring]
    have hR0 : R1 n=(Fintype.card (↥S):ℝ) := by rw [Fintype.card_coe]
    have hratio' := mul_le_mul_of_nonneg_right hratio (sq_nonneg ((Fintype.card (↥S):ℝ)*nuStar N b k T ell))
    unfold momentRatio at hratio'
    rw [hR0,hmu] at hratio'
    have heq : (Fintype.card (↥S):ℝ)*nuStar N b k T ell ^ 2*
        Real.exp ((k:ℝ)^2*P.tau ε n*P.delta ε n)*((Fintype.card (↥S):ℝ)+P.ordinaryError ε n)+
        (Fintype.card (↥S):ℝ)*((P.exceptional ε n+1:ℕ):ℝ)*nuStar N b k T ell*k*
          Real.exp (2*Real.sqrt ((k:ℝ)*b*((T:ℝ)/N))) =
        (Real.exp ((P.k ε n:ℝ)^2*P.tau ε n*P.delta ε n)*(1+P.ordinaryError ε n/(Fintype.card (↥S):ℝ))+
          P.badDebit ε n/((Fintype.card (↥S):ℝ)*nuStar N b k T ell))*((Fintype.card (↥S):ℝ)*nuStar N b k T ell)^2 := by
      rw [show P.k ε n=k by rfl]
      rw [←hbadexpr]
      field_simp [hν.ne',hR.ne']
    exact heq.le.trans hratio'
  obtain ⟨Y,rows,hrows,hcovered⟩:=marked_greedy_finite hN hk hkb hT (by positivity : 0<gn) heNat hcard hr0
    I M hI hmrange hmdeg ε 2 hε hε' (by norm_num) hpen' hmoment
  refine ⟨Y,rows,?_,?_,?_⟩
  · have hpos : 0<ε^2*((gn:ℝ)*T/ell)^2/(4*2*(Fintype.card C:ℝ)) := by positivity
    exact_mod_cast hpos.trans_le hcovered
  · simpa [hgn] using hrows
  · rw [hgn,hell,hr] at hcovered
    have hp : 0<P.r n := by rw [←hr]; positivity
    have hcov' : P.r n/(2*P.loss n)≤P.g n*(T:ℝ)/P.ell n := by
      unfold sigma at hcov
      convert hcov using 1; ring
    refine le_trans ?_ hcovered
    have hsq:=pow_le_pow_left₀ (by positivity : 0≤P.r n/(2*P.loss n)) hcov' 2
    calc
      _ = ε^2*(P.r n/(2*P.loss n))^2/(4*2*P.r n) := by field_simp [hp.ne',hP.ne'];ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) (by positivity)

end SharpSparseBases.WeightedAsymptotic.Parameters
