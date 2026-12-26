module
public import SharpSparseBases.AlgorithmMachineAdaptiveFamilyCompose
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open Turing StackLinker CountedStackCompiler ConditionalTM2
open AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource
variable {d:ℕ} {X P Q:Type} [DecidableEq X]
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem ready_scratch_update (save key:X) (hkey:key≠save)
    (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (u:ℕ) (side:Bool) (current:GridBox R N Z) (r:Finset (Fin C)) (s:HostBank (d:=d) (X:=X)→List Bool)
    (h:ready save (literalInvariant (X:=X) order inc fr (2*u+1)) (GreedyBox.canonicalOrder order) u
      (common fr) (RawRationalCosts.values (axisSizes R N order) fr) (reqs order (ThinScan.sourceRetained inc)) side current r s)
    (word:List Bool):
    ready save (literalInvariant (X:=X) order inc fr (2*u+1)) (GreedyBox.canonicalOrder order) u
      (common fr) (RawRationalCosts.values (axisSizes R N order) fr) (reqs order (ThinScan.sourceRetained inc)) side current r
      (Function.update s (.inr (.inr key)) word):=by
  refine ⟨?_,?_,?_⟩
  · have H:=h.1
    unfold literalInvariant at H ⊢
    simpa [Function.update_of_ne] using H
  · rw [Function.update_of_ne (by intro e;exact hkey (Sum.inr.inj (Sum.inr.inj e.symm)))]
    exact h.2.1
  · rw [←h.2.2]
    funext k;change List.map id _=List.map id _
    repeat rw [List.map_id]
    change Function.update s (.inr (.inr key)) word (roundSlot k)=s (roundSlot k)
    rw [Function.update_of_ne (residual_distinct k key)]

theorem queue_generated (save:X)
    (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (u:ℕ) (side:Bool) (current:GridBox R N Z) (r:Finset (Fin C)) (s:HostBank (d:=d) (X:=X)→List Bool)
    (h:ready save (literalInvariant (X:=X) order inc fr (2*u+1)) (GreedyBox.canonicalOrder order) u
      (common fr) (RawRationalCosts.values (axisSizes R N order) fr) (reqs order (ThinScan.sourceRetained inc)) side current r s)
    (generate:Finset (Fin C)→List (Trial (Fin C) (GridBox R N Z))):
    generated save (literalInvariant (X:=X) order inc fr (2*u+1)) (GreedyBox.canonicalOrder order) u
      (common fr) (RawRationalCosts.values (axisSizes R N order) fr) (reqs order (ThinScan.sourceRetained inc)) generate side current r
      (Function.update s (candidateKey d X) (TrialList.queueWire (TrialList.sourceBoxes (GreedyBox.canonicalOrder order) (generate r)))):=by
  refine ⟨?_,?_,?_⟩
  · apply literal_preserved order inc fr (2*u+1) s _ h.1
    intro j hj
    exact Function.update_of_ne (hj (.inner (.list .queue))) ..
  · have hk:(.inr (.inr save):HostBank (d:=d) (X:=X))≠candidateKey d X:=(residual_distinct (.inner (.list .queue)) save).symm
    rw [Function.update_of_ne hk]
    exact h.2.1
  · funext k;change List.map id _=_;rw [List.map_id]
    let q:DynamicLoop.Bank:=.inner (.list .queue)
    have h0:=congrFun h.2.2 k
    change List.map id _=_ at h0;rw [List.map_id] at h0
    by_cases he:k=q
    · subst k
      change Function.update s (candidateKey d X) _ (candidateKey d X)=_
      rw [Function.update_self]
      cases side <;> rfl
    · have hk:roundSlot (d:=d) (X:=X) k≠candidateKey d X:=fun e=>he (roundSlot_inj e)
      change Function.update s (candidateKey d X) _ (roundSlot k)=_
      change s (roundSlot k)=_ at h0
      rw [Function.update_of_ne hk,h0]
      cases k with
      | inner k=>cases k with
        | list k=>cases k with
          | queue=>exact (he rfl).elim
          | child k=>cases side <;> cases k <;> first | rfl | (casesm* TrialEvaluate.Field <;> rfl)
          | _=>cases side <;> rfl
        | round k=>cases side <;> cases k <;> rfl
        | current=>cases side <;> rfl
      | _=>rfl

noncomputable section
deriving instance Fintype for Phase
end

theorem finite_support [Fintype X] [Fintype P] [Fintype Q]
    (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (he:∀a b,e a≠g b) (p v:X) (hp:g (.scan .out)≠p) (hv:g (.scan .out)≠v) (hpv:p≠v)
    (side:Bool) (pivotM:Child (d:=d) (X:=X) P) (sampleM:Child (d:=d) (X:=X) Q)
    (pivotStart:P) (sampleStart:Q):∃S,TM1.Supports (Turing.TM2to1.tr
      (machine e g he p v hp hv hpv side pivotM sampleM pivotStart sampleStart)) S:=
  SingletonTape.finite_support _

def price (single pivot sample join:ℕ):ℕ:=single+pivot+sample+join+1

/-! The two still-external branch arguments are actual machine runs with
exact source-generated queue output and complete physical scratch cleanup.
There is no queue supplied to the machine at the start. -/
theorem encoded_source (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (he:∀a b,e a≠g b) (p v:X) (hp:g (.scan .out)≠p) (hv:g (.scan .out)≠v) (hpv:p≠v)
    (save:X) (side:Bool)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup) (seed:∀i,Z i)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction) (globalN:ℕ) (hN:0<N)
    (u U:ℕ) (current:GridBox R N Z) (r:Finset (Fin C)) (s:HostBank (d:=d) (X:=X)→List Bool)
    (hpos:∀i,0<axisSizes R N order i) (hU:∀i,axisSizes R N order i≤U) (hc:C<2^(2*u+1))
    (hs:ready save (literalInvariant (X:=X) order inc fr (2*u+1)) (GreedyBox.canonicalOrder order) u
      (common fr) (RawRationalCosts.values (axisSizes R N order) fr) (reqs order (ThinScan.sourceRetained inc)) side current r s)
    (hScratch:∀k,ClassRawHandoff.ratSlot (d:=d) k=.inr k→s (.inr (.inr (e k)))=[])
    (hGen:∀k,s (.inr (.inr (g k)))=[])
    (hp0:s (pivotKey p)=[]) (hv0:s (revKey v)=[])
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
      generated save (literalInvariant (X:=X) order inc fr (2*u+1)) O u (common fr)
        (RawRationalCosts.values (axisSizes R N order) fr) req (sourceGenerator order ho seed inc globalN hN mid last) side current r z:=by
  intro O rad req E A mid last singles pivots samples s1 s2 s3 T1 hpRun hsRun
  let M:=machine e g he p v hp hv hpv side pivotM sampleM pivotStart sampleStart
  obtain ⟨n,hn,h1⟩:=singleton_dynamic_parked e g he save side order ho hnd inc fr u U current r s hpos hU hc hs hScratch hGen
    Phase.singleton Phase.drain (fun _=>.pivot pivotStart) M (fun _=>rfl) (fun _=>rfl)
  rw [SingletonGenerator.sourceBoxes_recount] at h1
  change Ticks (TM2.step M) n ⟨some start,none,s⟩ ⟨some (.pivot pivotStart),none,s1⟩ at h1
  obtain ⟨t,ht,h2⟩:=hpRun
  obtain ⟨m,hm,h3⟩:=hsRun
  have h2':=liftChild pivotM M Phase.pivot (.sample sampleStart) (fun _=>rfl) pivotStart s1 s2 t h2
  have h3':=liftChild sampleM M Phase.sample (.join (.append false .reverse)) (fun _=>rfl) sampleStart s2 s3 m h3
  have h4:=joinRun g p v hp hv hpv M (fun _=>rfl) singles pivots samples s (hGen _) hp0 hv0
  let z:=Function.update s (candidateKey d X) (TrialList.queueWire (singles++pivots++samples))
  have h5:TM2.step M (⟨some .done,none,z⟩:Cfg (d:=d) (X:=X) (P:=P) (Q:=Q))=some ⟨none,none,z⟩:=rfl
  refine ⟨_,?_,z,ticks_join (ticks_join (ticks_join (ticks_join h1 h2') h3') h4) (ticks_one h5),rfl,?_⟩
  · change n≤T1 at hn
    unfold price;omega
  · have he:TrialList.sourceBoxes O (sourceGenerator order ho seed inc globalN hN mid last r)=singles++pivots++samples:=
      CandidateFamilyJoin.sourceBoxes_families order ho seed E globalN A hN mid last r
    dsimp only [z]
    rw [←he]
    exact queue_generated save order inc fr u side current r s hs (sourceGenerator order ho seed inc globalN hN mid last)
end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
