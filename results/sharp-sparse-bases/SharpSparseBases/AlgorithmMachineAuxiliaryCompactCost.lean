module
public import SharpSparseBases.AlgorithmMachineAuxiliaryCompactOrdinary
public import SharpSparseBases.AlgorithmAuxiliaryProgram
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open AdaptiveFamilyCompose AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget RawLargeSource
open Filter Topology Real
open scoped BigOperators
open WeightedAsymptotic WeightedAsymptotic.Parameters
set_option maxHeartbeats 2000000 in
/-- The compact machine's actual returned box, rather than a separately
chosen witness, satisfies the source asymptotic size guarantees. The
additional alphabet cap is the explicit-alphabet input convention of the
physical construction. All other size guards follow from the source range. -/
theorem encoded_compact_auxiliary_small_sides {d:ℕ} (R N C:ℕ→ℕ) (Z:ℕ→Fin d→Type)
    [∀ n i,Fintype (Z n i)] [∀ n i,DecidableEq (Z n i)] [∀ n i,Nonempty (Z n i)]
    (order:∀ n i,List (Z n i)) (horder:∀ n i z,z∈order n i) (hnd:∀n i,(order n i).Nodup)
    (seed:∀n i,Z n i)
    (input:∀ n,Fin (C n)→List (GridCell (Fin (R n)) (Fin (N n)) (Z n))) (hndInc:∀n c,(input n c).Nodup)
    (μ:∀ n,Fin (C n)→GridCell (Fin (R n)) (Fin (N n)) (Z n)→ℝ)
    (Q:ℕ→ℝ) (H:LowerCountingRange (d+2) (fun n=>(N n:ℝ)) (fun n=>(C n:ℝ)) (fun _=>1))
    (hN0:∀n,0<N n)
    (hR:LogScale (fun n=>(N n:ℝ)) (fun n=>(R n:ℝ)) 1)
    (hQ:LogScale (fun n=>(N n:ℝ)) Q 0)
    (hRN:∀ᶠ n in atTop,(R n:ℝ)≤N n)
    (hZ:∀ᶠ n in atTop,∀i,1/(Fintype.card (Z n i):ℝ)≤Q n/(N n:ℝ))
    (hZcap:∀ᶠ n in atTop,∀i,Fintype.card (Z n i)≤N n)
    (hμ:∀n c,RequestMass (input n c).toFinset (μ n c))
    (hcoll:∀ᶠ n in atTop,∀c i,collisionProbability (fun j=>gridDelete j)
      (input n c).toFinset (μ n c) i≤1/((R n:ℝ)*Fintype.card (GridTuple (Z n)))) :
    ∃M k:ℕ,∀ δ:ℝ,0<δ→∀ᶠ n in atTop,
      let sizes:=axisSizes (R n) (N n) (order n)
      let qs:=reqs (order n) (input n)
      let S0:=RawPadding.compactSize (N n) (C n) sizes qs
      let compact:=sourceWire (N n) (C n) sizes qs
      let O:=GreedyBox.canonicalOrder (R:=R n) (N:=N n) (order n)
      ∃ B:GridBox (R n) (N n) (Z n),
        auxiliaryProgram (order n) (horder n) (seed n) (input n) (hN0 n)=some B ∧
        (∀ a,boxCovers (fun c=>(input n c).toFinset) B a) ∧
        (gridBoxCost (fun _=>1) 1 B:ℝ)≤(1+δ)*sparseValue (d+2) (N n) (C n) ∧
        ((∑ i,((B.middle i).card:ℝ))+B.last.card)≤δ*sparseValue (d+2) (N n) (C n) ∧
        ∃t≤M*(S0+1)^k,∃z s final,
          ∃tape:TapeCfg (@MainAlphabet d) (MainPhase d) (Option Bool),
          TrCfg ⟨none,none,final⟩ tape ∧
          Ticks (TM1.step (tr (mainMachine d))) t (packedTape S0 (mainInput d compact)) tape ∧
          project (mainHostLayout d) final=s ∧
          project (AuxiliaryIngress.hostLayout d (ActualFrame d)) s=z ∧
          ∃side,z (roundSlot (.inner (DynamicLoop.swap side .current)))=Recount.sourceRow O B ∧
            z (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))=Bitmap.mask (∅:Finset (Fin (C n))):=by
  obtain ⟨M,k,hMachine⟩:=encoded_compact_auxiliary_polynomial d
  refine ⟨M,k,?_⟩
  intro δ hδ
  have hCost:=auxiliaryProgram_small_sides R N C Z order horder seed input μ Q H hN0 hR hQ hRN hZ hμ hcoll δ hδ
  have hsmall:=sizes_only_cutoff_eventually_absent (h:=d+2) (by omega) N C H
  have hRat:=log_m_div_L (d+2) (by omega) (fun n=>(N n:ℝ)) (fun n=>(C n:ℝ)) (fun _=>1)
    H.N_atTop H.m_pos H.P_pos H.P_small H.J_small
  have hLt:(1:ℝ)/(d+2:ℕ)<1:=by
    apply (div_lt_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast (show 1<d+2 by omega)
  have hCN:∀ᶠ n in atTop,C n≤N n:=by
    filter_upwards [hRat.eventually (gt_mem_nhds hLt), H.N_atTop.eventually_gt_atTop 1,H.m_pos] with n hlt hn hc
    have hlog:= (div_lt_iff₀ (Real.log_pos hn)).mp hlt
    have hle: (C n:ℝ)<N n:=(Real.log_lt_log_iff hc (by linarith)).mp (by simpa using hlog)
    exact_mod_cast hle.le
  filter_upwards [hCost,hsmall,hCN,H.N_atTop.eventually_gt_atTop 1,H.m_pos,hRN,hZcap] with n hCostn hSmall hCNn hNn hCn hRNn hZcapn
  rcases hCostn with ⟨B,hB,hcov,hcost,hside⟩
  have hRnat:R n≤N n:=by exact_mod_cast hRNn
  have hCnat:0<C n:=by exact_mod_cast hCn
  have hNtwo:2≤N n:=by exact_mod_cast (show (1:ℝ)<N n from hNn)
  have hNE:∀c,input n c≠[]:=by
    intro c he
    have Hc:∑ x∈(input n c).toFinset,μ n c x=1:=(hμ n c).2
    simp [he] at Hc
  obtain ⟨out,hout,t,ht,flag,z,s,final,tape,hRel,hRun,hFinal,hProj,hFrame,hResult⟩:=
    hMachine (order n) (horder n) (hnd n) (seed n) hRnat hZcapn hCnat hCNn hNtwo (hN0 n)
      (input n) (hndInc n) hNE
  have hEq:out=B:=Option.some.inj (hout.symm.trans hB)
  subst out
  rcases hResult with hLarge|hSmallResult
  · exact False.elim (Nat.not_lt_of_ge hSmall hLarge.1)
  · obtain ⟨_,hflag,side,hready,hmask,hres⟩:=hSmallResult
    subst flag
    exact ⟨B,hB,hcov,hcost,hside,t,ht,z,s,final,tape,hRel,hRun,hFinal,hProj,side,hmask,hres⟩
end SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
