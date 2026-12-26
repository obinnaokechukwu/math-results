module
public import SharpSparseBases.AlgorithmMachineCompactWeightedPolynomial
public import SharpSparseBases.AlgorithmMachineGuardedSourceUpper
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactWeightedHost
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open AdaptiveFamilyCompose AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource
open Filter Topology Real
open scoped BigOperators
open WeightedAsymptotic WeightedAsymptotic.Parameters
set_option maxHeartbeats 2500000 in
/-- Physical compact-input computation achieves the actual weighted
asymptotic source bound. The alphabet cap and duplicate-free listing
specify the executable finite input convention; the other numerical
guards are consequences of the original fixed range. -/
theorem encoded_compact_weighted_upper {d:ℕ} (par:Parameters d)
    (Amax Q Δ:ℕ→ℝ) (H:par.FixedRange Amax)
    (R N C:ℕ→ℕ) (Z:ℕ→Fin d→Type)
    [∀ n i,Fintype (Z n i)] [∀ n i,DecidableEq (Z n i)] [∀ n i,Nonempty (Z n i)]
    (order:∀ n i,List (Z n i)) (horder:∀ n i z,z∈order n i) (hnd:∀n i,(order n i).Nodup)
    (seed:∀n i,Z n i)
    (input:∀ n,Fin (C n)→List (GridCell (Fin (R n)) (Fin (N n)) (Z n))) (hndInc:∀n c,(input n c).Nodup)
    (μ:∀ n,Fin (C n)→GridCell (Fin (R n)) (Fin (N n)) (Z n)→ℝ)
    (fr:ℕ→Fin (d+2)→Fraction) (hrow:∀n,(fr n 0).value=1)
    (hmW:∀ n (i:Fin d),((fr n i.castSucc.succ).value:ℝ)=par.W i.castSucc n)
    (hlW:∀ n,((fr n (Fin.last (d+1))).value:ℝ)=par.W (Fin.last d) n)
    (hN:∀n,(N n:ℝ)=par.N n) (hN0:∀n,0<N n) (hm:∀n,(C n:ℝ)=par.m n)
    (hR:LogScale par.N (fun n=>(R n:ℝ)) 1) (hQ:LogScale par.N Q 0)
    (hRN:∀ᶠ n in atTop,(R n:ℝ)≤par.N n)
    (hZ:∀ᶠ n in atTop,∀i,1/(Fintype.card (Z n i):ℝ)≤Q n/par.N n)
    (hZcap:∀ᶠ n in atTop,∀i,Fintype.card (Z n i)≤N n)
    (hΔ:∀ᶠ n in atTop,1≤Δ n ∧ (⌈((d+2:ℕ):ℝ)^2*Δ n⌉₊:ℝ)≤Amax n)
    (hμ:∀n c,RequestMass (input n c).toFinset (μ n c))
    (hcoll:∀ᶠ n in atTop,∀c i,collisionProbability (fun j=>gridDelete j)
      (input n c).toFinset (μ n c) i≤Δ n/((R n:ℝ)*Fintype.card (GridTuple (Z n)))) :
    ∃M k:ℕ,∀ζ:ℝ,0<ζ→∀ᶠ n in atTop,
      let sizes:=axisSizes (R n) (N n) (order n)
      let qs:=reqs (order n) (input n)
      let mid:=fun i:Fin d=>(fr n i.castSucc.succ).value
      let last:=(fr n (Fin.last (d+1))).value
      let rawCompact:=CompactIngress.compactInput (N n) sizes qs (fr n)
      let O:=GreedyBox.canonicalOrder (R:=R n) (N:=N n) (order n)
      let v:=UnaryHornerCircuit.evalFrom CompactWidthHorner.gates 0
        (CompactWidthHorner.seed (P d) (L d) rawCompact.length)
      ∃B:GridBox (R n) (N n) (Z n),
        guardedRationalProgram (order n) (horder n) (seed n) (input n) (hN0 n) mid last=some B ∧
        (∀a,boxCovers (fun c=>(input n c).toFinset) B a) ∧
        (gridBoxCost mid last B:ℝ)≤(1+ζ)*((d+2:ℕ):ℝ)/(d+1:ℕ)*par.m n*par.J n/par.L n ∧
        ∃t≤M*(rawCompact.length+1)^k,∃z,
          ∃tape:TapeCfg Alphabet (Phase d (L d)) (Option Bool),
          TrCfg (finalCfg none none z v) tape ∧
          Ticks (TM1.step (tr (machine d (L d)))) t
            (packedTape rawCompact.length (initial d (L d) rawCompact)) tape ∧
          ∃side,z (roundSlot (.inner (DynamicLoop.swap side .current)))=Recount.sourceRow O B ∧
            z (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))=Bitmap.mask (∅:Finset (Fin (C n))):=by
  obtain ⟨M,k,hMachine⟩:=encoded_compact_weighted_polynomial d
  refine ⟨M,k,?_⟩
  intro ζ hζ
  have hCost:=guardedProgram_weighted_upper par Amax Q Δ H R N C Z order horder seed input μ
    (fun n i=>(fr n i.castSucc.succ).value) (fun n=>(fr n (Fin.last (d+1))).value)
    hmW hlW hN hN0 hm hR hQ hRN hZ hΔ hμ hcoll ζ hζ
  have hsmall:=par.fixed_guard Amax H
  have hRat:LogScale par.N par.m (1/(d+2:ℕ)):=par.fixed_m_scale Amax H
  have hLt:(1:ℝ)/(d+2:ℕ)<1:=by
    apply (div_lt_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast (show 1<d+2 by omega)
  have hCN:∀ᶠ n in atTop,C n≤N n:=by
    filter_upwards [hRat.2.eventually (gt_mem_nhds hLt), H.N_top.eventually_gt_atTop 1,H.m_pos] with n hlt hn hc
    have hlog:= (div_lt_iff₀ (Real.log_pos hn)).mp hlt
    have hle:par.m n<par.N n:=(Real.log_lt_log_iff hc (by linarith)).mp (by simpa using hlog)
    rw [←hN n,←hm n] at hle
    exact_mod_cast hle.le
  have hNum:∀ᶠ n in atTop,∀i,0≤(fr n i).numerator:=by
    filter_upwards [Filter.eventually_all.mpr H.W_range] with n hW
    intro i
    have hval:0≤(fr n i).value:=by
      refine Fin.cases ?_ (fun j=>?_) i
      · simp [hrow]
      · refine Fin.lastCases ?_ (fun k=>?_) j
        · have h:0≤((fr n (Fin.last (d+1))).value:ℝ):=by rw [hlW];exact zero_le_one.trans (hW (Fin.last d)).1
          exact_mod_cast h
        · have h:0≤((fr n k.castSucc.succ).value:ℝ):=by rw [hmW];exact zero_le_one.trans (hW k.castSucc).1
          exact_mod_cast h
    have hpos:(0:ℚ)<(fr n i).denominator:=by exact_mod_cast (fr n i).positive
    have hp:=mul_nonneg hval hpos.le
    unfold Fraction.value at hp
    rw [div_mul_cancel₀ _ hpos.ne'] at hp
    exact_mod_cast hp
  filter_upwards [hCost,hsmall,hCN,H.m_pos,hRN,hZcap,hNum] with n hCostn hSmall hCNn hCn hRNn hZcapn hNumn
  rcases hCostn with ⟨B,hB,hcov,hcost⟩
  have hSmallNat:N n≤(C n)^(2*(d+2)):=by rw [←hN n,←hm n] at hSmall;exact_mod_cast hSmall
  have hRnat:R n≤N n:=by rw [←hN n] at hRNn;exact_mod_cast hRNn
  have hCnat:0<C n:=by rw [←hm n] at hCn;exact_mod_cast hCn
  have hNE:∀c,input n c≠[]:=by
    intro c he
    have Hc:∑ x∈(input n c).toFinset,μ n c x=1:=(hμ n c).2
    simp [he] at Hc
  obtain ⟨out,hout,hcov',t,ht,flag,z,tape,hRel,hRun,hResult⟩:=
    hMachine (order n) (horder n) (hnd n) (seed n) hRnat hZcapn hCnat hCNn (hN0 n)
      (input n) (hndInc n) hNE (fr n) hNumn (hrow n)
  have hEq:out=B:=Option.some.inj (hout.symm.trans hB)
  subst out
  rcases hResult with hLarge|hSmallResult
  · exact False.elim (Nat.not_lt_of_ge hSmallNat hLarge.1)
  · obtain ⟨_,hflag,side,hready,hmask,hres⟩:=hSmallResult
    subst flag
    exact ⟨B,hB,hcov,hcost,t,ht,z,tape,hRel,hRun,side,hmask,hres⟩
end SharpSparseBases.Algorithm.Binary.CompactWeightedHost
