module
public import SharpSparseBases.AlgorithmMachineWeightedTrialPrefixSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPrefixGuarded
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open DescriptorPrefixInput DescriptorCandidateCycle
open SharpSparseBases.Algorithm
theorem encoded_source_preserved {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ) (hg:0<g) (hk:0<k)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let w:=source I marks y c g k hR hP hK
    let U:=outputP X
    let ok:=decide (0<Jmean B g k I marks ∧ 0<Kmean B k I marks)
    ∃ n≤4*V+11+fanPrice w+B*DescriptorPrefixRepeat.roundP X U,∃ s:CBank→List Bool,
      Ticks (TM2.step machine) n
        (cfg (some .start) (some (decide (0≤J))) (DescriptorPrefixPreparedRun.input w).stk)
        (cfg none (some ok) s) ∧
      (∀ q,s (.source (sources q))=w q) ∧
      (if ok then ∃ word:List (ColumnToken B N),word.length=B ∧
         chooseScore (signedTerms B g k I marks) [] (columnSupports B N)=some word ∧
         s (.child DescriptorPrefixPreparedRun.prefixOwner)=PrefixRankAppend.wire (PrefixSelect.ranks word)
       else s=(DescriptorPrefixPreparedRun.input w).stk):=by
  intro V J w U ok
  let common:=DescriptorActualTerms.common B g k I marks
  let jp:=decide (0≤J);let jnz:=decide (0<J.natAbs);let nz:=decide (0<common)
  have hgate:(jp && jnz && nz)=ok:=guard_exact (B:=B) (Nat.zero_lt_of_lt a.isLt) hg hk I marks
  have hflags:=scan_source I marks y c a g k hR hP hK
  cases hO:ok with
  | false=>
    have hg':(jp&&jnz&&nz)=false:=hgate.trans hO
    have hstop:TM2.step machine (cfg (some (.prefix jp jnz nz (.fan fanStart))) none (DescriptorPrefixPreparedRun.input w).stk)=
      some (cfg none (some false) (DescriptorPrefixPreparedRun.input w).stk):=by
      simp [cfg,TM2.step,machine,hg',TM2.stepAux]
    refine ⟨4*V+10,by omega,_,?_,?_,rfl⟩
    · have h:=ticks_join hflags (ConditionalTM2.ticks_one hstop)
      convert h using 1
    · intro q
      change w ((Fintype.equivFin Source).symm ((Fintype.equivFin Source) q))=w q
      rw [Equiv.symm_apply_apply]
  | true=>
    have hg':(jp&&jnz&&nz)=true:=hgate.trans hO
    obtain ⟨word,hLen,hw,n,hn,s,h,hpre⟩:=DescriptorPrefixPreparedRun.encoded_source X I marks y c i j a d g k
      hy hc hi hj ha hd hR hP hK hRX hCX hNX hX
    have h':Ticks (TM2.step (DescriptorPrefixPreparedRun.machine nz jp jnz (!jp||!jnz) true)) n
        ⟨some (.fan fanStart),none,(DescriptorPrefixPreparedRun.input w).stk⟩
        ⟨none,none,(DescriptorPrefixPreparedRun.output w s).stk⟩:=by
      rw [show (!jp||!jnz)=decide (0≤(-(J:ℚ)).num) by exact DescriptorPrefixFlags.neg_flag J,
        ←DescriptorPrefixFlags.common_flag common];exact h
    have hrun:=prefix_run jp jnz nz _ _ n hg' h'
    change n≤fanPrice w+B*DescriptorPrefixRepeat.roundP X U+1 at hn
    refine ⟨(4*V+9)+(n+1),by omega,_,ticks_join hflags hrun,?_,word,hLen,hw,hpre⟩
    intro q
    change w ((Fintype.equivFin Source).symm ((Fintype.equivFin Source) q))=w q
    rw [Equiv.symm_apply_apply]
end SharpSparseBases.Algorithm.Binary.DescriptorPrefixGuarded
namespace SharpSparseBases.Algorithm.Binary.WeightedTrialPrefix
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open SharpSparseBases.Algorithm
open DescriptorCanonicalRanks DescriptorCandidateCycle
open WeightedPrefixJoin (IBank PBank ISource PSource Bank Alphabet source_view prefixLayout prefixOwner owners)
open DescriptorInitialPair (sourceWords priceJ priceK)
theorem encoded_source_preserved {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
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
      (∀ q,s (.initial (.source (DescriptorInitialPair.sources q)))=wI q) ∧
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
  obtain ⟨q,hq,sp,hPfx,hSource,hpre⟩:=DescriptorPrefixGuarded.encoded_source_preserved X I marks y c i j a d g k hg hk
    hy hc hi hj ha hd hR hP hK hRX hCX hNX hX
  obtain ⟨s,h2,hout,_⟩:=prefix_run g k t (wP .remaining) (wP .idx) (wP .den) wP jp ok sp q hView hPfx
  have e:=congrFun hout (some (.child DescriptorPrefixPreparedRun.prefixOwner))
  change (s prefixOwner).map id=sp (.child DescriptorPrefixPreparedRun.prefixOwner) at e
  rw [List.map_id] at e
  change p≤DescriptorInitialPair.fanPrice wI+priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+
      20*V^2+18*V+14 at hp
  change q≤4*V+11+DescriptorPrefixInput.fanPrice wP+B*DescriptorPrefixRepeat.roundP X U at hq
  refine ⟨p+(q+1),?_,s,ticks_join h1 h2,?_,?_⟩
  · unfold clock;omega
  · intro a
    have ee:=congrFun hout (some (.source (DescriptorPrefixInput.sources (.shared a))))
    change (s (WeightedPrefixJoin.sourceSlot ((Fintype.equivFin PSource).symm ((Fintype.equivFin PSource) (.shared a))))).map id=sp (.source (DescriptorPrefixInput.sources (.shared a))) at ee
    rw [Equiv.symm_apply_apply,List.map_id] at ee
    exact ee.trans (hSource (.shared a))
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
