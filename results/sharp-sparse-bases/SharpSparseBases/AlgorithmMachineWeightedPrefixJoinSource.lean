module
public import SharpSparseBases.AlgorithmMachineWeightedPrefixJoin
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedPrefixJoin
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open SharpSparseBases.Algorithm
open DescriptorCanonicalRanks DescriptorCandidateCycle
open DescriptorInitialPair (sourceWords priceJ priceK jOwner commonOwner)
def prefixOwner:Bank:=.prefix DescriptorPrefixPreparedRun.prefixOwner
noncomputable def input (w:ISource→List Bool) (remaining index den:List Bool):Cfg:=
  cfg (some (.initial (.fan DescriptorInitialPair.fanStart))) none
    (owners (DescriptorInitialPreparedRun.input w).stk (fun _=>[]) remaining index den)
theorem source_view {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (s:DescriptorInitialPair.Bank→List Bool)
    (hJ:s jOwner=(bits (RawScoreLoop.initialWidth R C N B g k) (WeightedIntegerScore.Jnum B g k I marks).natAbs).reverse)
    (hKword:s commonOwner=(bits (RawScoreLoop.initialWidth R C N B g k)
       (2*((WeightedIntegerScore.Knum B k I marks).natAbs*(g*k)))).reverse):
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let wI:=sourceWords I marks y c g k hR hP hK
    let wP:=DescriptorPrefixInput.source I marks y c g k hR hP hK
    ∀ q,owners (DescriptorInitialPreparedRun.output wI (decide (0≤J)) s).stk (fun _=>[])
      (wP .remaining) (wP .idx) (wP .den) (sourceSlot q)=wP q:=by
  intro J wI wP q
  cases q with
  | shared a=>
    change wI ((Fintype.equivFin ISource).symm ((Fintype.equivFin ISource) a))=wI a
    rw [Equiv.symm_apply_apply]
  | jmag=>exact hJ
  | common=>exact hKword
  | _=>rfl
theorem encoded_source {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let wI:=sourceWords I marks y c g k hR hP hK
    let wP:=DescriptorPrefixInput.source I marks y c g k hR hP hK
    let U:=outputP X
    let clock:=DescriptorInitialPair.fanPrice wI+priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+
      20*V^2+18*V+14+(4*V+11+DescriptorPrefixInput.fanPrice wP+B*DescriptorPrefixRepeat.roundP X U)+1
    ∃ word:List (ColumnToken B N),word.length=B ∧
      chooseScore (signedTerms B g k I marks) [] (columnSupports B N)=some word ∧
      ∃ n≤clock,∃ s:Bank→List Bool,
      Ticks (TM2.step (machine g k)) n (input wI (wP .remaining) (wP .idx) (wP .den)) (cfg none none s) ∧
      s prefixOwner=PrefixRankAppend.wire (PrefixSelect.ranks word):=by
  intro V wI wP U clock
  let J:=WeightedIntegerScore.Jnum B g k I marks
  let jp:=decide (0≤J)
  obtain ⟨p,hp,si,hI,hJ,hKword⟩:=DescriptorInitialPreparedRun.encoded X I marks y c i j a d g k
    hy hc hi hj ha hd hR hP hK hRX hCX hNX hX
  let t:=(DescriptorInitialPreparedRun.output wI jp si).stk
  have h1:=initial_run g k (DescriptorInitialPreparedRun.input wI).stk t (some jp)
    (wP .remaining) (wP .idx) (wP .den) p hI
  have hView:=source_view I marks y c g k hR hP hK si hJ hKword
  obtain ⟨word,hLen,hword,q,hq,sp,hPfx,hpre⟩:=DescriptorPrefixFlags.encoded_source X I marks y c i j a d g k
    hy hc hi hj ha hd hR hP hK hRX hCX hNX hX
  obtain ⟨s,h2,hout,_⟩:=prefix_run g k t (wP .remaining) (wP .idx) (wP .den) wP jp sp q hView hPfx
  have hword':s prefixOwner=PrefixRankAppend.wire (PrefixSelect.ranks word):=by
    have e:=congrFun hout (some (.child DescriptorPrefixPreparedRun.prefixOwner))
    change (s prefixOwner).map id=sp DescriptorPrefixPreparedRun.prefixOwner at e
    rw [List.map_id] at e
    exact e.trans hpre
  change p≤DescriptorInitialPair.fanPrice wI+priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+
      20*V^2+18*V+14 at hp
  change q≤4*V+11+DescriptorPrefixInput.fanPrice wP+B*DescriptorPrefixRepeat.roundP X U at hq
  refine ⟨word,hLen,hword,p+(q+1),?_,s,ticks_join h1 h2,hword'⟩
  unfold clock;omega
end SharpSparseBases.Algorithm.Binary.WeightedPrefixJoin
