module
public import SharpSparseBases.AlgorithmMachineAdaptiveFamilyClean
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open Turing StackLinker CountedStackCompiler ConditionalTM2
open AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget
variable {d:ℕ} {X P Q:Type} [DecidableEq X]
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def familyJoinBound (d S:ℕ):ℕ:=2*(4*(ambientBound d S+1)^(d+5))*(2*((d+2)*ambientBound d S)+2)+11
def generatorBound (d S Tp Ts:ℕ):ℕ:=price (singletonParkBound d S) Tp Ts (familyJoinBound d S)

theorem source_parameters (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hCN:C≤N) (hsmall:N≤C^(2*(d+2)))
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let u:=RawArithmeticBudget.weightedWidth N sizes qs fr
    (∀i,sizes i≤singletonAmbient d S) ∧ C<2^(2*u+1) ∧ N≤ambientBound d S:=by
  intro sizes qs S u
  have hLen:qs.length=C:=by simp [qs,reqs,Recount.sourceRequests]
  have hZ':∀i,(order i).length≤N:=fun i=>(order_length_card order ho hnd i).trans_le (hZ i)
  have hBounds:=AxisCompactWidth.small_guard_bound N sizes qs fr (by simpa [hLen] using hsmall)
    (axisSizes_le order hR hZ') (by simpa [hLen] using hCN)
  change N≤(AxisCompactWidth.augmentedSize N qs.length sizes qs fr)^(2*(d+2)) ∧ _ at hBounds
  rw [hLen] at hBounds
  obtain ⟨hN,_,_⟩:=hBounds
  change N≤S^(2*(d+2)) at hN
  have hA:N≤ambientBound d S:=hN.trans (Nat.pow_le_pow_left (by omega) _)
  have hwEq:u=RawPadding.chooseWidth (fun _=>P_common (d+2) S) N C sizes qs:=by simp [u,RawArithmeticBudget.weightedWidth,S,hLen]
  have hFit:=RawPadding.chooseWidth_fit (fun _=>P_common (d+2) S) N C sizes qs (by omega)
  rw [←hwEq] at hFit
  refine ⟨?_,hFit.2.2.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),hA⟩
  intro i
  have H:=((axisSizes_le order hR hZ') i).trans hA
  change sizes i≤ambientBound d S at H
  change sizes i≤_
  unfold singletonAmbient;omega

theorem family_join_compact_bound (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hCN:C≤N) (hsmall:N≤C^(2*(d+2))) (hN:0<N)
    (seed:∀i,Z i) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction) (r:Finset (Fin C)):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let E:=orderedThin inc
    let mid:=fun i:Fin d=>(fr i.castSucc.succ).value
    let last:=(fr (Fin.last (d+1))).value
    CandidateFamilyJoin.price (TrialList.sourceBoxes O (allSingleTrials order E r mid last))
      (TrialList.sourceBoxes O (allPivotTrials order E r mid last))≤familyJoinBound d S:=by
  intro sizes qs S O E mid last
  obtain ⟨_,_,hA⟩:=source_parameters order ho hnd hR hZ hCN hsmall inc fr
  have hZ':∀i,(order i).length≤N:=fun i=>(order_length_card order ho hnd i).trans_le (hZ i)
  have hK:O.length≤(d+2)*ambientBound d S:=by
    rw [canonical_length]
    exact RawSmallPrep.size_sum_bound sizes _ (fun i=>(axisSizes_le order hR hZ' i).trans hA)
  have hB:=sourceCandidateBound_polynomial R N C order (ambientBound d S) (hR.trans hA) hA (hCN.trans hA)
    (fun i=>(hZ' i).trans hA)
  have hJ:=CandidateFamilyJoin.source_price_bound order ho seed E N (actualA (sourceVolume (R:=R) (Z:=Z)) E) hN mid last r
  refine hJ.trans ?_
  unfold familyJoinBound
  gcongr

theorem encoded_clean_compact (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (he:∀a b,e a≠g b) (p v:X) (hp:g (.scan .out)≠p) (hv:g (.scan .out)≠v) (hpv:p≠v)
    (save:X) (side:Bool)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup) (seed:∀i,Z i)
    (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hCN:C≤N) (hsmall:N≤C^(2*(d+2))) (hN:0<N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (current:GridBox R N Z) (r:Finset (Fin C)) (s:HostBank (d:=d) (X:=X)→List Bool)
    (hpos:∀i,0<axisSizes R N order i)
    (pivotM:Child (d:=d) (X:=X) P) (sampleM:Child (d:=d) (X:=X) Q) (pivotStart:P) (sampleStart:Q)
    (Tp Ts:ℕ):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let u:=RawArithmeticBudget.weightedWidth N sizes qs fr
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let req:=reqs order (ThinScan.sourceRetained inc)
    let E:=orderedThin inc
    let A:=actualA (sourceVolume (R:=R) (Z:=Z)) E
    let mid:=fun i:Fin d=>(fr i.castSucc.succ).value
    let last:=(fr (Fin.last (d+1))).value
    let singles:=TrialList.sourceBoxes O (allSingleTrials order E r mid last)
    let pivots:=TrialList.sourceBoxes O (allPivotTrials order E r mid last)
    let samples:=TrialList.sourceBoxes O (allSampleTrials order ho seed E N A r hN mid last)
    let s1:=Function.update s (singleKey g) (TrialList.queueWire singles)
    let s2:=Function.update s1 (pivotKey p) (TrialList.queueWire pivots)
    let s3:=Function.update s2 (candidateKey d X) (TrialList.queueWire samples)
    ready save (cleanInvariant (X:=X) order inc fr (2*u+1)) O u (common fr)
      (RawRationalCosts.values sizes fr) req side current r s →
    (∃t≤Tp,Ticks (TM2.step pivotM) t ⟨some pivotStart,none,s1⟩ ⟨none,none,s2⟩) →
    (∃t≤Ts,Ticks (TM2.step sampleM) t ⟨some sampleStart,none,s2⟩ ⟨none,none,s3⟩) →
    ∃n≤generatorBound d S Tp Ts,∃z,
      Ticks (TM2.step (machine e g he p v hp hv hpv side pivotM sampleM pivotStart sampleStart)) n
       ⟨some start,none,s⟩ ⟨none,none,z⟩ ∧
      generated save (cleanInvariant (X:=X) order inc fr (2*u+1)) O u (common fr)
        (RawRationalCosts.values sizes fr) req (sourceGenerator order ho seed inc N hN mid last) side current r z:=by
  intro sizes qs S u O req E A mid last singles pivots samples s1 s2 s3 hReady hP hS
  obtain ⟨hU,hc,_⟩:=source_parameters order ho hnd hR hZ hCN hsmall inc fr
  obtain ⟨n,hn,z,hRun,_,hGen⟩:=encoded_clean e g he p v hp hv hpv save side order ho hnd seed inc fr N hN
    u (singletonAmbient d S) current r s hpos hU hc hReady pivotM sampleM pivotStart sampleStart Tp Ts hP hS
  have hSingle:=singleton_park_compact_bound order ho hnd hR hZ hCN hsmall hpos inc fr r
  have hJoin:=family_join_compact_bound order ho hnd hR hZ hCN hsmall hN seed inc fr r
  refine ⟨n,hn.trans ?_,z,hRun,hGen⟩
  unfold generatorBound price
  gcongr

end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
