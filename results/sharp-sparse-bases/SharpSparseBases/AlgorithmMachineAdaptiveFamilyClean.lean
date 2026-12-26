module
public import SharpSparseBases.AlgorithmMachineAdaptiveCleanLiteralTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open Turing StackLinker CountedStackCompiler ConditionalTM2
open AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource
variable {d:ℕ} {X P Q:Type} [DecidableEq X]
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_clean (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (he:∀a b,e a≠g b) (p v:X) (hp:g (.scan .out)≠p) (hv:g (.scan .out)≠v) (hpv:p≠v)
    (save:X) (side:Bool)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup) (seed:∀i,Z i)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction) (globalN:ℕ) (hN:0<N)
    (u U:ℕ) (current:GridBox R N Z) (r:Finset (Fin C)) (s:HostBank (d:=d) (X:=X)→List Bool)
    (hpos:∀i,0<axisSizes R N order i) (hU:∀i,axisSizes R N order i≤U) (hc:C<2^(2*u+1))
    (hs:ready save (cleanInvariant (X:=X) order inc fr (2*u+1)) (GreedyBox.canonicalOrder order) u
      (common fr) (RawRationalCosts.values (axisSizes R N order) fr) (reqs order (ThinScan.sourceRetained inc)) side current r s)
    (pivotM:Child (d:=d) (X:=X) P) (sampleM:Child (d:=d) (X:=X) Q) (pivotStart:P) (sampleStart:Q)
    (Tp Ts:ℕ):
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let rad:=ClassRawHandoff.reversed (axisSizes R N order)
    let req:=reqs order (ThinScan.sourceRetained inc)
    let E:=orderedThin inc
    let A:=actualA (sourceVolume (R:=R) (Z:=Z)) E
    let mid:=fun i:Fin d=>(fr i.castSucc.succ).value
    let last:=(fr (Fin.last (d+1))).value
    let singles:=TrialList.sourceBoxes O (allSingleTrials order E r mid last)
    let pivots:=TrialList.sourceBoxes O (allPivotTrials order E r mid last)
    let samples:=TrialList.sourceBoxes O (allSampleTrials order ho seed E globalN A r hN mid last)
    let s1:=Function.update s (singleKey g) (TrialList.queueWire singles)
    let s2:=Function.update s1 (pivotKey p) (TrialList.queueWire pivots)
    let s3:=Function.update s2 (candidateKey d X) (TrialList.queueWire samples)
    let T1:=singletonParkPrice d (RawSingleton.inputSize U (2*u+1) req (Bitmap.mask r))
      (RawSingleton.clock rad U (2*u+1) req (Bitmap.mask r))
    (∃t≤Tp,Ticks (TM2.step pivotM) t ⟨some pivotStart,none,s1⟩ ⟨none,none,s2⟩) →
    (∃t≤Ts,Ticks (TM2.step sampleM) t ⟨some sampleStart,none,s2⟩ ⟨none,none,s3⟩) →
    ∃n≤price T1 Tp Ts (CandidateFamilyJoin.price singles pivots),∃z,
      Ticks (TM2.step (machine e g he p v hp hv hpv side pivotM sampleM pivotStart sampleStart)) n
       ⟨some start,none,s⟩ ⟨none,none,z⟩ ∧
      z=Function.update s (candidateKey d X) (TrialList.queueWire (singles++pivots++samples)) ∧
      generated save (cleanInvariant (X:=X) order inc fr (2*u+1)) O u (common fr)
        (RawRationalCosts.values (axisSizes R N order) fr) req (sourceGenerator order ho seed inc globalN hN mid last) side current r z:=by
  intro O rad req E A mid last singles pivots samples s1 s2 s3 T1 hP hS
  have hReady:ready save (literalInvariant (X:=X) order inc fr (2*u+1)) O u (common fr)
      (RawRationalCosts.values (axisSizes R N order) fr) req side current r s:=
    ⟨hs.1.1,hs.2.1,hs.2.2⟩
  obtain ⟨n,hn,z,hRun,hz,hGen⟩:=encoded_source e g he p v hp hv hpv save side order ho hnd seed inc fr globalN hN
    u U current r s hpos hU hc hReady (fun k _=>hs.1.2 (e k)) (fun k=>hs.1.2 (g k))
    (hs.1.2 p) (hs.1.2 v) pivotM sampleM pivotStart sampleStart Tp Ts hP hS
  refine ⟨n,hn,z,hRun,hz,⟨⟨hGen.1,?_⟩,hGen.2.1,hGen.2.2⟩⟩
  intro x
  rw [hz]
  have hk:(.inr (.inr x):HostBank (d:=d) (X:=X))≠candidateKey d X:=(residual_distinct (.inner (.list .queue)) x).symm
  rw [Function.update_of_ne hk]
  exact hs.1.2 x

end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
