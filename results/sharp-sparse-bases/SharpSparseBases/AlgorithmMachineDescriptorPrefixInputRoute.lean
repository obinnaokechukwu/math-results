module
public import SharpSparseBases.AlgorithmMachineDescriptorInitialPreparedRun
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixRepeatSource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPrefixInput
open Turing CountedStackCompiler
open SharpSparseBases.Algorithm
open DescriptorAllCandidates DescriptorCandidateCycle DescriptorCanonicalRanks
open DescriptorInitialPair (sourceWords countJ)
inductive Source | shared (s:DescriptorInitialPair.Source) | remaining | common | jmag | idx | den
 deriving DecidableEq,Repr,Fintype
def empty:Source:=.shared .empty
def oldRoute (b:GBank):Source:=
  if DescriptorCandidateRearm.keep b then
    if b=DescriptorPrefixStep.remainingBank then .remaining else
    match b with
    | .base (.mag .common)=>.common
    | .base (.mag .jmag)=>.jmag
    | _=>.shared (DescriptorInitialPair.genRoute false b)
  else empty
def source {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q):Source→List Bool:=
  let V:=PrefixSelect.integerCandidateWidth R C N B g k
  let J:=WeightedIntegerScore.Jnum B g k I marks
  let common:=DescriptorActualTerms.common B g k I marks
  let ix:=countJ R B N hR hP+(pairs R C hK).length-1
  fun
  | .shared s=>sourceWords I marks y c g k hR hP hK s
  | .remaining=>List.replicate (B-1) false
  | .common=>(bits V common).reverse
  | .jmag=>(bits V J.natAbs).reverse
  | .idx=>List.replicate ix false
  | .den=>MultiplierProduct.wire V (List.replicate (RawArgmax.termCount R C N B) 1)
def old {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q):GBank→List Bool:=
  source I marks y c g k hR hP hK ∘ oldRoute
theorem base_weight_other {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common common':ℕ) (J J':ℤ) (pre:List (ColumnToken B N)) (V:ℕ)
    (b:PenaltyTupleCore.Bank) (hc:b≠.mag .common) (hj:b≠.mag .jmag):
    DescriptorFamilies.baseState I marks y c k common J pre V 0 [false] b=
      DescriptorFamilies.baseState I marks y c k common' J' pre V 0 [false] b:=by
  cases b with
  | mag b=>cases b <;> first | rfl | contradiction
  | _=>rfl
theorem frame_exact {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q) (hB:0<B):
    frame I marks y c g k ([]:List (ColumnToken B N)) hB (old I marks y c g k hR hP hK):=by
  intro col b hb
  let V:=PrefixSelect.integerCandidateWidth R C N B g k
  let D:=DescriptorRadixInit.dim R C N B
  let J:=WeightedIntegerScore.Jnum B g k I marks
  let Cn:=DescriptorActualTerms.common B g k I marks
  let pre:List (ColumnToken B N):=[xAt [] hB col]
  change source I marks y c g k hR hP hK (oldRoute b)=
    DescriptorFamilies.state I marks y c k Cn J pre V 0 [false]
      (DescriptorRankConsumer.initialRank (K:=1) D).stk
      (DescriptorRankConsumer.initialRank (K:=3) D).stk
      (DescriptorRankConsumer.initialRank (K:=5) D).stk b
  unfold oldRoute
  simp only [hb,ite_true]
  by_cases hr:b=DescriptorPrefixStep.remainingBank
  · subst b;rw [ite_eq_left rfl,DescriptorPrefixStep.remaining_word];rfl
  · rw [ite_eq_right hr]
    have e:=DescriptorInitialPair.genRoute_exact I marks y c g k hR hP hK false b
    cases b with
    | base b=>
      have hp:DescriptorFamilyLayout.Bank.base b≠DescriptorCandidateRearm.prefixBank:=by intro h;rw [h] at hb;contradiction
      have hi:DescriptorFamilyLayout.Bank.base b≠DescriptorCandidateRearm.indexBank:=by intro h;rw [h] at hb;contradiction
      have hw:DescriptorFamilyLayout.Bank.base b≠DescriptorCandidateRearm.jobBank:=by intro h;rw [h] at hb;contradiction
      by_cases hc:b=.mag .common
      · subst b;rfl
      by_cases hj:b=.mag .jmag
      · subst b;rfl
      have hs:source I marks y c g k hR hP hK
          (match DescriptorFamilyLayout.Bank.base b with
          | .base (.mag .common)=>.common | .base (.mag .jmag)=>.jmag
          | _=>.shared (DescriptorInitialPair.genRoute false (.base b)))=
          sourceWords I marks y c g k hR hP hK (DescriptorInitialPair.genRoute false (.base b)):=by
        cases b with
        | mag b=>cases b <;> first | rfl | contradiction
        | _=>rfl
      refine hs.trans ?_
      change _=DescriptorFamilies.baseState I marks y c k Cn J pre V 0 [false] b
      have ee:=DescriptorPrefixStep.base_other I marks y c k Cn J ([]:List (ColumnToken B N)) pre V b hp hi hw hr
      rw [←ee,base_weight_other I marks y c k Cn (g*k) J 0 [] V b hc hj]
      change _=DescriptorFamilies.baseState I marks y c k (g*k) 0 [] V 0 [false] b
      change sourceWords I marks y c g k hR hP hK (DescriptorInitialPair.genRoute false (.base b))=
        DescriptorFamilies.baseState I marks y c k (g*k) 0 [] V (countJ R B N hR hP-1) [false] b at e
      rw [e]
      -- Index is scratch and thus never kept.
      cases b with
      | base b=>cases b with
        | none=>rfl
        | some b=>cases b with
          | source b=>
            have h:b≠19:=by intro h;subst b;exact hi rfl
            simp [DescriptorFamilies.baseState,PenaltyTupleLoop.cfg,PenaltyTupleCore.owners,DescriptorTupleLoad.owners,
              PenaltySourceState.state,FiniteFanout.owners,PenaltySourceState.blank,Function.update_of_ne h]
          | _=>rfl
      | _=>rfl
    | dim i=>rfl
    | pairCap=>rfl
    | pairQuery=>rfl
    | _=>contradiction
end SharpSparseBases.Algorithm.Binary.DescriptorPrefixInput
