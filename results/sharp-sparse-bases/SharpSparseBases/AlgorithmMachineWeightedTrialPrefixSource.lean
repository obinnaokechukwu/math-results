module
public import SharpSparseBases.AlgorithmMachineWeightedTrialPrefix
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedTrialPrefix
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open SharpSparseBases.Algorithm
open DescriptorCanonicalRanks DescriptorCandidateCycle
open WeightedPrefixJoin (IBank PBank ISource PSource Bank Alphabet source_view prefixLayout prefixOwner owners)
open DescriptorInitialPair (sourceWords priceJ priceK)
noncomputable def input (w:ISource→List Bool) (remaining index den:List Bool):Cfg:=
  cfg (some (.initial (.fan DescriptorInitialPair.fanStart))) none
    (owners (DescriptorInitialPreparedRun.input w).stk (fun _=>[]) remaining index den)
theorem encoded_source {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ) (hg:0<g) (hk:0<k)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let wI:=sourceWords I marks y c g k hR hP hK
    let wP:=DescriptorPrefixInput.source I marks y c g k hR hP hK
    let U:=outputP X
    let ok:=decide (0<Jmean B g k I marks ∧ 0<Kmean B k I marks)
    let clock:=DescriptorInitialPair.fanPrice wI+priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+
      20*V^2+18*V+14+(4*V+11+DescriptorPrefixInput.fanPrice wP+B*DescriptorPrefixRepeat.roundP X U)+1
    ∃ n≤clock,∃ s:WeightedPrefixJoin.Bank→List Bool,
      Ticks (TM2.step (machine g k)) n (input wI (wP .remaining) (wP .idx) (wP .den)) (cfg none (some ok) s) ∧
      (if ok then ∃ word:List (ColumnToken B N),word.length=B ∧ chooseScore (signedTerms B g k I marks) [] (columnSupports B N)=some word ∧
        s prefixOwner=PrefixRankAppend.wire (PrefixSelect.ranks word) else s prefixOwner=[]):=by
  intro V wI wP U ok clock
  let J:=WeightedIntegerScore.Jnum B g k I marks
  let jp:=decide (0≤J)
  obtain ⟨p,hp,si,hI,hJ,hKword⟩:=DescriptorInitialPreparedRun.encoded X I marks y c i j a d g k
    hy hc hi hj ha hd hR hP hK hRX hCX hNX hX
  let t:=(DescriptorInitialPreparedRun.output wI jp si).stk
  have h1:=initial_run g k (DescriptorInitialPreparedRun.input wI).stk t (some jp)
    (wP .remaining) (wP .idx) (wP .den) p hI
  have hView:=source_view I marks y c g k hR hP hK si hJ hKword
  obtain ⟨q,hq,sp,hPfx,hpre⟩:=DescriptorPrefixGuarded.encoded_source X I marks y c i j a d g k hg hk
    hy hc hi hj ha hd hR hP hK hRX hCX hNX hX
  obtain ⟨s,h2,hout,_⟩:=prefix_run g k t (wP .remaining) (wP .idx) (wP .den) wP jp ok sp q hView hPfx
  have e:=congrFun hout (some (.child DescriptorPrefixPreparedRun.prefixOwner))
  change (s prefixOwner).map id=sp (.child DescriptorPrefixPreparedRun.prefixOwner) at e
  rw [List.map_id] at e
  change p≤DescriptorInitialPair.fanPrice wI+priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+
      20*V^2+18*V+14 at hp
  change q≤4*V+11+DescriptorPrefixInput.fanPrice wP+B*DescriptorPrefixRepeat.roundP X U at hq
  refine ⟨p+(q+1),?_,s,ticks_join h1 h2,?_⟩
  · unfold clock;omega
  · change (if ok then _ else _) at hpre
    cases hO:ok with
    | false=>
      rw [hO] at hpre
      change sp=(DescriptorPrefixPreparedRun.input wP).stk at hpre
      rw [e,hpre];rfl
    | true=>
      rw [hO] at hpre
      obtain ⟨word,hLen,hword,hRank⟩:=hpre
      exact ⟨word,hLen,hword,e.trans hRank⟩
end SharpSparseBases.Algorithm.Binary.WeightedTrialPrefix
