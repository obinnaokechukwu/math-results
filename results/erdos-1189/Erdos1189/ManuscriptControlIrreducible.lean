module
public import Erdos1189.ManuscriptTableDefinitions
public import Erdos1189.ControlMomentScalars
public import Erdos1189.ControlTypeGeometry
public import Erdos1189.ActualBinScaleBounds
public import Erdos1189.ActualTableRoom
public import Erdos1189.ActualTypeGeometry
public import Erdos1189.TableMultiplierNumerics
public import Erdos1189.PhysicalControlProposition
public import Erdos1189.PrimeBinLarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology BigOperators Classical

private theorem control_moment_transfer (m h k tags n:ℕ) (R T H:ℝ)
    (hk:h=k) (hRT:R≤T) (hR:0≤R)
    (hBound:(tags:ℝ)^m*(((m*k+1:ℕ):ℝ)+(1+8*(k:ℝ)*T+(n:ℝ)))^(m*k)≤H) :
    (tags:ℝ)^m*(((m*h+1:ℕ):ℝ)+(1+8*(h:ℝ)*R+(n:ℝ)))^(m*h)≤H := by
  subst k
  have hbase:((m*h+1:ℕ):ℝ)+(1+8*(h:ℝ)*R+(n:ℝ))≤
      ((m*h+1:ℕ):ℝ)+(1+8*(h:ℝ)*T+(n:ℝ)):=by
    linarith only [mul_le_mul_of_nonneg_left hRT (show 0≤8*(h:ℝ) by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (by positivity)).trans hBound

private theorem control_free_transfer (b h k N D:ℕ) (L R T C:ℝ)
    (hk:h=k) (hRT:R≤T) (hN:(N:ℝ)≤L) (hC:0≤C)
    (hRoot:L*(2/(D:ℝ))*Real.exp (2*(b:ℝ)/(D:ℝ)+8*(k:ℝ)*T)≤1)
    (hRate:(((b+1)^k*N:ℕ):ℝ)*C*Real.exp (2*(b:ℝ)/(D:ℝ)+16*(k:ℝ)*T)≤1) :
    (N:ℝ)*(2/(D:ℝ))*Real.exp (2*(b:ℝ)/(D:ℝ)+8*(h:ℝ)*R)≤1 ∧
      (((b+1)^h*N:ℕ):ℝ)*C*Real.exp (2*(b:ℝ)/(D:ℝ)+16*(h:ℝ)*R)≤1 := by
  subst k
  have hL0:0≤L:=(Nat.cast_nonneg N).trans hN
  have hm8:Real.exp (2*(b:ℝ)/(D:ℝ)+8*(h:ℝ)*R)≤Real.exp (2*(b:ℝ)/(D:ℝ)+8*(h:ℝ)*T):=
    Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left hRT (show 0≤8*(h:ℝ) by positivity)))
  have hm16:Real.exp (2*(b:ℝ)/(D:ℝ)+16*(h:ℝ)*R)≤Real.exp (2*(b:ℝ)/(D:ℝ)+16*(h:ℝ)*T):=
    Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left hRT (show 0≤16*(h:ℝ) by positivity)))
  exact ⟨(mul_le_mul (mul_le_mul_of_nonneg_right hN (by positivity)) hm8
      (Real.exp_pos _).le (by positivity)).trans hRoot,
    (mul_le_mul_of_nonneg_left hm16 (by positivity)).trans hRate⟩

/-- Uniform original controller for the actual retained bins and the
same selected control prime labels used in the physical multiplier table.
Every positive multiplicity bounded by the full actual roster is allowed. -/
theorem manuscript_control_irreducible_eventually {ε C:ℝ} (K:ConstructionParameters ε C) :
    ∀ᶠ z:ℝ in atTop,∀ (P:PrimeBinParameters) (L:List ℝ)
      (M:ManuscriptControlLabels P z K.delta K.eta L),
      P.lo=z^K.delta→P.mid=z^K.alpha→P.hi=z^(1/2-K.eta)→P.β=1+K.theta→P.h=K.h→
      0<(retainedLargeIndex P).card→
      ∀ w:ConstructionType (retainedLargeEmbedding P) (fun a=>rawPrimeBinEnd P a.val) ⌊z⌋₊→ℕ,
      (∀ A,0<w A ∧ w A≤actualFullCount ⌊z^K.delta⌋₊ ⌊z^K.lam⌋₊ A)→
      RowIrreducible M.labels.p constructionRowSupport
        (univ : Finset (ConstructionRow w (M.labels.p .root) (fun a v=>M.labels.p (.code a v))
          (fun i=>M.labels.p (.switch i)) (retainedPrimeLevel P) ⌊z^K.mu⌋₊
          (manuscriptCodeCounts P ⌊z^K.mu⌋₊) (constructionWstar w))) := by
  obtain ⟨B,hB,hBinCount⟩:=actual_bin_log_bound K
  obtain ⟨E,hE,hPopulation⟩:=retainedPrimeBin_population_bound
  let B0:=B+E/K.delta
  have hB0:0≤B0:=add_nonneg hB (div_nonneg hE K.delta_pos.le)
  have hGap:=K.eta_control
  have hDeltaHalf:K.delta<1/2:=by linarith [hGap.2.2.2.2.2.1]
  obtain ⟨T,hT,hRec⟩:=control_prime_reciprocal_bound K.delta K.delta_pos hDeltaHalf
  obtain ⟨C0,hC0,hFree⟩:=control_free_scalars_eventually K B0 T hB0 hT
  obtain ⟨H0,hH0,hMoment⟩:=control_moment_scalar_bounds K B0 T hB0 hT
  have hRoom:=actual_table_full_room_eventually B0 K.delta K.lam K.mu K.h hB0
    K.delta_pos K.lam_pos (by linarith [K.lam_gap,K.mu_pos]) K.h_eq
  filter_upwards [eventually_ge_atTop (2:ℝ),(tendsto_rpow_atTop K.delta_pos).eventually_ge_atTop (5:ℝ),
    hBinCount,hRec,hFree,hMoment,hRoom,control_alphabet_scalars_eventually K B0 hB0,
    root_inspection_room_eventually K.delta B0 K.delta_pos hB0,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with z hz hlo5 hBinCount hRec hFree hMoment hRoom hSc hRoot hLog
  intro P L M hlo hmid hhi hβ hhP hb w hw
  have hz1:1<z:=by linarith
  have hz0:0<z:=by linarith
  let I:=RetainedPrimeBin P
  let Q:=RetainedPrimeCode P
  let b:ℕ:=(retainedLargeIndex P).card
  let large:=retainedLargeEmbedding P
  let u:I→ℕ:=fun a=>rawPrimeBinEnd P a.val
  let x:=⌊z⌋₊
  let Y:=⌊z^K.delta⌋₊
  let J:=⌊z^K.lam⌋₊
  let D:=⌊z^K.mu⌋₊
  let N:=⌊z^(K.mu/2)⌋₊
  let h:=P.h
  have hEq:h=K.h:=hhP
  let m:=K.moment
  let Cfree:=C0*z^(-K.mu)
  let H:=H0*(1+Real.log z)^(2*(m*K.h))*z^((m:ℝ)*K.lam)
  let p:∀ a:I,Q a→ℕ:=fun a q=>M.labels.p (.prime a q)
  let r:=M.labels.p .root
  let s:I→Fin h→ℕ:=fun a v=>M.labels.p (.code a v)
  let t:Fin b→ℕ:=fun i=>M.labels.p (.switch i)
  let l:=retainedPrimeLevel P
  let d:=manuscriptBinDigits P D
  let c:=manuscriptCodeCounts P D
  have hpPrime:∀ a q,(p a q).Prime:=fun a q=>M.labels.prime (.prime a q)
  have hp:∀ a q,0<p a q:=fun a q=>(hpPrime a q).pos
  have hpInj:Function.Injective (fun q:Σ a:I,Q a=>p q.1 q.2):=by
    intro a a' he
    have hh:retainedPrimeLabel P a.1 a.2=retainedPrimeLabel P a'.1 a'.2:=by
      change M.labels.p (.prime a.1 a.2)=M.labels.p (.prime a'.1 a'.2) at he
      rwa [M.labels.pattern,M.labels.pattern] at he
    exact retainedPrimeLabel_inj P hh
  have hpMem:∀ a q,p a q∈rawPrimeBin P a.val:=by
    intro a q
    change M.labels.p (.prime a q)∈_
    rw [M.labels.pattern]
    exact roundedBin_subset _ _ _ (retainedPrimeLabel_mem P a q)
  have hpLo:∀ a q,z^K.delta<(p a q:ℝ):=fun a q=>hlo ▸ (rawPrimeBin_prime_range P a.val (hpMem a q)).2.2.1
  have hpHi:∀ a q,(p a q:ℝ)≤z^(1/2-K.eta):=fun a q=>hhi ▸ (rawPrimeBin_prime_range P a.val (hpMem a q)).2.2.2
  have hpMid:∀ j:Fin b,∀ q:Q (large j),z^K.alpha<(p (large j) q:ℝ):=by
    intro j q
    change z^K.alpha<(M.labels.p (.prime (large j) q):ℝ)
    rw [M.labels.pattern,←hmid]
    exact (retainedPrimeLabel_large P (large j) q).mp ⟨j,rfl⟩
  have hBin:∀ a q,p a q≤u a:=fun a q=>(rawPrimeBin_end P a.val (hpMem a q)).1
  have hRatio:∀ a q,(u a:ℝ)≤(1+K.theta)*(p a q:ℝ):=by
    intro a q
    rw [←hβ]
    exact (rawPrimeBin_end P a.val (hpMem a q)).2
  have hu:∀ a,0<u a:=(actual_bin_endpoint_bounds z K.eta x P hz1 K.eta_pos hhi rfl).1
  have hPair:∀ a a',u a*u a'≤x:=(actual_bin_endpoint_bounds z K.eta x P hz1 K.eta_pos hhi rfl).2.1
  have huX:∀ a,u a≤x:=(actual_bin_endpoint_bounds z K.eta x P hz1 K.eta_pos hhi rfl).2.2
  have hQ:∀ a,Fintype.card (Q a)=(l a)^h:=retainedPrimeCard P
  have hl:∀ a,0<l a:=retainedPrimeLevel_pos P
  have hCard:∀ a,Fintype.card (Q a)≤u a:=control_bin_card_bound u p hpInj (fun a q=>⟨hp a q,hBin a q⟩)
  have hQhi:∀ a,(Fintype.card (Q a):ℝ)≤z^(1/2:ℝ):=by
    intro a
    have h1:(Fintype.card (Q a):ℝ)≤(u a:ℝ):=by exact_mod_cast hCard a
    have h2:(u a:ℝ)≤z^(1/2-K.eta):=hhi ▸ rawPrimeBin_end_le P a.val
    exact h1.trans (h2.trans (Real.rpow_le_rpow_of_exponent_le hz1.le (by linarith [K.eta_pos])))
  have hIcard:(Fintype.card I:ℝ)≤B0*Real.log z:=(hBinCount P hlo hhi hβ).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (div_nonneg hE K.delta_pos.le)) (by linarith))
  have hbI:b≤Fintype.card I:=by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective large large.injective
  have hbLog:(b:ℝ)≤B0*Real.log z:=(show (b:ℝ)≤Fintype.card I by exact_mod_cast hbI).trans hIcard
  have hBpoly:(b:ℝ)≤B0*(1+Real.log z):=hbLog.trans (by nlinarith)
  have hIpoly:(Fintype.card I:ℝ)≤B0*(1+Real.log z):=hIcard.trans (by nlinarith)
  have hRecSum:(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ))≤T:=by
    let A:Finset ℕ:=univ.image (fun q:Σ a:I,Q a=>p q.1 q.2)
    have hA:∀ a∈A,a.Prime∧z^K.delta<(a:ℝ)∧(a:ℝ)≤z^(1/2:ℝ):=by
      intro a ha
      obtain ⟨q,_,rfl⟩:=mem_image.mp ha
      exact ⟨hpPrime _ _,hpLo _ _,(hpHi _ _).trans (Real.rpow_le_rpow_of_exponent_le hz1.le (by linarith [K.eta_pos]))⟩
    have hSum:=hRec A hA
    unfold A at hSum
    rwa [sum_image hpInj.injOn] at hSum
  have hLen:∀ A:ConstructionType large u x,A.val.card≤h:=retained_type_length P z K.delta x hz1 K.delta_pos hlo (hhP.trans K.h_eq) (Nat.floor_le hz0.le) large
  have hFull:∀ j,constructionWstar (actualFullCount (large:=large) (u:=u) (x:=x) Y J) j+1<D:=
    hRoom P b x Y J hIcard hlo hhP (Nat.floor_le hz0.le) le_rfl large
  have hW:∀ j,0<constructionWstar w j ∧ constructionWstar w j+1<D:=by
    intro j
    exact ⟨actual_Wstar_pos w huX (fun A=>(hw A).1) j,
      (Nat.add_le_add_right (constructionWstar_mono w _ (fun A=>(hw A).2) j) 1).trans_lt (hFull j)⟩
  obtain ⟨hD0,hDlo,hSmall,hLarge,hCode,hPopulationRoom,hSwitch⟩:=hSc
  have hDpos:0<D:=hD0
  have hHpos:0<h:=P.h_pos
  have hSroom:∀ a v,l a≤s a v:=by
    intro a v
    have hPower:((l a^K.h:ℕ):ℝ)≤z^(1/2:ℝ):=by rw [←hhP,←hQ];exact hQhi a
    exact (hCode (l a) (s a v) hPower (M.codeLower a v)).le
  have hLbig:∀ j q,8*h*D≤p (large j) q:=by
    intro j q
    calc
      8*h*D=8*K.h*D:=congrArg (fun k:ℕ=>8*k*D) hEq
      _≤p (large j) q:=(hLarge _ (hpMid j q).le).1
  have hDp:∀ j q,D≤p (large j) q:=by
    intro j q
    have h1:=hLbig j q
    exact (Nat.le_mul_of_pos_left _ (show 0<8*h by omega)).trans h1
  have hsmall:∀ a,(∀ j:Fin b,large j≠a)→d a=1:=fun a ha=>manuscriptBinDigits_small P D a ha
  have hlarge:∀ j,d (large j)=D:=manuscriptBinDigits_large P D
  have hSplit:∀ a q,2*d a+2*h≤p a q ∧ 0<d a:=by
    intro a q
    by_cases ha:∃ j:Fin b,large j=a
    · obtain ⟨j,rfl⟩:=ha
      rw [hlarge]
      refine ⟨?_,hDpos⟩
      calc
        2*D+2*h=2*D+2*K.h:=congrArg (fun k:ℕ=>2*D+2*k) hEq
        _≤p (large j) q:=(hLarge _ (hpMid j q).le).2
    · rw [hsmall a (fun j hj=>ha ⟨j,hj⟩)]
      refine ⟨?_,by decide⟩
      calc
        2*1+2*h=2+2*K.h:=congrArg (fun k:ℕ=>2+2*k) hEq
        _≤p a q:=hSmall _ (hpLo a q).le
  have hcExact:∀ a q,∑ v,c a q v=p a q-d a:=by
    intro a q
    change (∑ v:Fin h,balancedCodeCount (retainedPrimeLabel P a q) (d a) h v)=_
    rw [balancedCodeCount_sum _ _ _ hHpos]
    change _=M.labels.p (.prime a q)-_
    rw [M.labels.pattern]
  have hc :∀ a q,(∑ v,c a q v)<p a q:=by
    intro a q
    rw [hcExact]
    exact Nat.sub_lt (hp a q) (hSplit a q).2
  have hbig:∀ a q v,2*p a q<4*h*c a q v:=by
    intro a q v
    have hSplit' := hSplit a q
    change 2*M.labels.p (.prime a q)<4*h*balancedCodeCount (retainedPrimeLabel P a q) (d a) h v
    rw [M.labels.pattern]
    change 2*d a+2*h≤M.labels.p (.prime a q) ∧ 0<d a at hSplit'
    rw [M.labels.pattern] at hSplit'
    exact (balancedCodeCount_bounds _ _ _ hHpos hSplit'.2 hSplit'.1 v).2.1
  have hd:∀ a q,d a≤p a q:=by intro a q;have h:= (hSplit a q).1;omega
  have hP:∀ a,(∀ j:Fin b,large j≠a)→∀ q,16*h*(l a)^h≤p a q:=by
    intro a _ q
    rw [←hQ]
    have hmul:16*h*Fintype.card (Q a)=16*K.h*Fintype.card (Q a):=congrArg (fun k:ℕ=>16*k*Fintype.card (Q a)) hEq
    rw [hmul]
    apply hPopulationRoom _ _ (u a) ?_ (hRatio a q) (hp a q)
    have hPop:=hPopulation P z K.delta hz1 K.delta_pos (hlo ▸ hlo5) (by rw [hlo]) a
    have hPop' : (Fintype.card (Q a):ℝ)≤(E/K.delta)*(u a:ℝ)/Real.log z:=by
      have he:(E/K.delta)/Real.log z*(u a:ℝ)=(E/K.delta)*(u a:ℝ)/Real.log z:=by ring
      rwa [he] at hPop
    exact hPop'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (Nat.cast_nonneg _)) (by linarith))
  have hDc:∀ j q,(∑ v,c (large j) q v)≤p (large j) q-D:=by intro j q;rw [hcExact,hlarge]
  have hAllPrime: (∑ a:I,Fintype.card (Q a))≤⌊z^(1/2-K.eta)⌋₊:=
    total_bin_primes_le p _ hpInj (fun a q=>⟨hp a q,Nat.le_floor (hpHi a q)⟩)
  have hSwitchCost:∀ i:Fin b,2*(∑ j:{j:Fin b // j≤ i},
      (∑ _q:Q (large j.val),(D-constructionWstar w j.val-(if j.val< i then 1 else 0))))<t i:=by
    intro i
    let f:{j:Fin b // j≤ i}→I:=fun j=>large j.val
    have hf:Function.Injective f:=fun a b he=>Subtype.ext (large.injective he)
    have hPartial:(∑ j:{j:Fin b // j≤ i},Fintype.card (Q (large j.val)))≤⌊z^(1/2-K.eta)⌋₊:=by
      calc
        _=∑ a∈(univ:Finset {j:Fin b // j≤ i}).image f,Fintype.card (Q a):=by rw [sum_image hf.injOn]
        _≤∑ a:I,Fintype.card (Q a):=sum_le_sum_of_subset (subset_univ _)
        _≤_:=hAllPrime
    have hCharge:(∑ j:{j:Fin b // j≤ i},∑ _q:Q (large j.val),
      (D-constructionWstar w j.val-(if j.val< i then 1 else 0)))≤D*⌊z^(1/2-K.eta)⌋₊:=by
      calc
        _≤∑ j:{j:Fin b // j≤ i},∑ _q:Q (large j.val),D:=sum_le_sum fun j _=>sum_le_sum fun q _=> (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        _=D*(∑ j:{j:Fin b // j≤ i},Fintype.card (Q (large j.val))):=by simp [←mul_sum,Nat.mul_comm]
        _≤_:=Nat.mul_le_mul_left _ hPartial
    have hSw:=hSwitch ⌊z^(1/2-K.eta)⌋₊ (t i) (Nat.floor_le (Real.rpow_nonneg hz0.le _)) (M.switchLower i)
    exact (Nat.mul_le_mul_left 2 hCharge).trans_lt (by simpa only [Nat.mul_assoc] using hSw)
  have hTags:Fintype.card (Σ A:ConstructionType large u x,Fin (w A))≤(Fintype.card I+1)^h*J:=by
    rw [Fintype.card_sigma]
    calc
      _≤∑ _A:ConstructionType large u x,J:=sum_le_sum fun A _=>by simpa only [Fintype.card_fin] using (hw A).2.trans (actualFullCount_le_H Y J A)
      _=Fintype.card (ConstructionType large u x)*J:=by simp
      _≤_:=Nat.mul_le_mul_right _ (constructionType_card_bound hLen)
  obtain ⟨_,hNpos,hHnon,_,hBad,hMomentBound⟩:=hMoment
  have hMoment' := hMomentBound (Fintype.card I) (Fintype.card (Σ A:ConstructionType large u x,Fin (w A))) hIpoly (by rw [←hEq];exact hTags)
  let R:ℝ:=∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)
  have hR0:0≤R:=by unfold R; positivity
  have hMomentFinal : (Fintype.card (Σ A:ConstructionType large u x,Fin (w A)):ℝ)^m*
      (((m*h+1:ℕ):ℝ)+(1+8*(h:ℝ)*R+(Fintype.card I:ℝ)))^(m*h)≤H:=
    control_moment_transfer m h K.h (Fintype.card (Σ A:ConstructionType large u x,Fin (w A)))
      (Fintype.card I) R T H hEq hRecSum hR0 hMoment'
  have hBadFinal:(x:ℝ)*H/(N:ℝ)^m≤z⁻¹^4:=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.floor_le hz0.le) hHnon) (by positivity)).trans hBad.le
  obtain ⟨_,_,hCfree,hCP,hFreeRate,hFreeRoot⟩:=hFree
  have hNhi:(N:ℝ)≤z^(K.mu/2):=Nat.floor_le (Real.rpow_nonneg hz0.le _)
  have hCF0:0≤Cfree:=by unfold Cfree;positivity
  obtain ⟨hFreeRootActual,hRateActual⟩:=control_free_transfer b h K.h N D (z^(K.mu/2)) R T Cfree
    hEq hRecSum hNhi hCF0 (hFreeRoot b hBpoly) (hFreeRate b hBpoly)
  have hCPActual:∀ q∈allLargePrimes large,16*(h:ℝ)/(p q.1 q.2:ℝ)≤Cfree:=by
    intro q hq
    have hqL:= (mem_filter.mp hq).2
    change ∃ j:Fin b,large j=q.1 at hqL
    obtain ⟨j,hj⟩:=hqL
    have hpL:z^K.alpha<(p q.1 q.2:ℝ):=by
      change z^K.alpha<(M.labels.p (.prime q.1 q.2):ℝ)
      rw [M.labels.pattern,←hmid]
      exact (retainedPrimeLabel_large P q.1 q.2).mp ⟨j,hj⟩
    have hnum : 16*(h:ℝ)=16*(K.h:ℝ):=congrArg (fun k:ℕ=>16*(k:ℝ)) hEq
    rw [hnum]
    exact hCP _ hpL.le
  have hLargeActual:∀ q∈allLargePrimes large,8*h*D≤p q.1 q.2:=by
    intro q hq
    have hqL:= (mem_filter.mp hq).2
    change ∃ j:Fin b,large j=q.1 at hqL
    obtain ⟨j,hj⟩:=hqL
    have hpL:z^K.alpha<(p q.1 q.2:ℝ):=by
      change z^K.alpha<(M.labels.p (.prime q.1 q.2):ℝ)
      rw [M.labels.pattern,←hmid]
      exact (retainedPrimeLabel_large P q.1 q.2).mp ⟨j,hj⟩
    have hnum:8*h*D=8*K.h*D:=congrArg (fun k:ℕ=>8*k*D) hEq
    rw [hnum]
    exact (hLarge _ hpL.le).1
  have hRootRoom:Y+1≤r-b:=hRoot r b M.rootLower hbLog
  have hRootB:b≤r:=by omega
  have hpowX : z^(1/2-K.eta)≤z^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hz1.le (by linarith [K.eta_pos])
  have hXPrime:∀ j q,(p (large j) q:ℝ)≤z:=fun j q=>(hpHi _ _).trans (hpowX.trans_eq (Real.rpow_one z))
  have hSmallTuples:∀ i (z':TestCandidate (Q:=Q) w i),(Fintype.card (SmallTypeTuple (Q:=Q) z'.1.1.val):ℝ)≤z:=
    fun i z'=>(show (Fintype.card (SmallTypeTuple (Q:=Q) z'.1.1.val):ℝ)≤(x:ℝ) by exact_mod_cast control_small_tuple_card z'.1.1.val hu hCard).trans (Nat.floor_le hz0.le)
  have hAlphabet : ∀ a,0<constructionAlphabet r s t p a:=by
    intro a;cases a <;> exact (M.labels.prime _).pos
  let dummy:∀ a:I,Q a:=fun a _=>⟨0,hl a⟩
  have hmain:=construction_rows_irreducible (w:=w) (root:=r) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c)
    p hHpos hDpos hSroom hl hQ hp hc hbig hP hDp hDc hSwitchCost m hLen
    (fun q=>hpPrime q.1 q.2) hpInj (actual_pattern_large_product w p hp hBin)
    H N hHnon hNpos hMomentFinal z hz hBadFinal hFreeRootActual hLargeActual Cfree hCfree hCPActual hRateActual
    hXPrime hSmallTuples hRootB (fun i=>(M.labels.prime (.switch i)).pos) hW d hcExact hd hsmall hlarge hAlphabet
    (fun A=>(hw A).1) dummy (construction_small_occurs hb hPair) (fun j i _=>hPair _ _)
  have hpEq:constructionAlphabet r s t p=M.labels.p:=by funext a;cases a <;> rfl
  rwa [hpEq] at hmain

end Erdos1189
