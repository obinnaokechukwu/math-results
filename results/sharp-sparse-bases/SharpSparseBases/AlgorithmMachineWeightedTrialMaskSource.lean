module
public import SharpSparseBases.AlgorithmMachineWeightedGreedyBound
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedTrialMask
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open SharpSparseBases.Algorithm WeightedGreedy
open DescriptorCanonicalRanks DescriptorCandidateCycle
open DescriptorInitialPair (sourceWords priceJ priceK)
open WeightedGreedyRoute (greedyBound)
noncomputable def input (w:ISource→List Bool) (remaining index den t mid:List Bool):Cfg:=
  cfg (some (.trial (.initial (.fan DescriptorInitialPair.fanStart)))) none
    (owners (WeightedTrialPrefix.input w remaining index den).stk t mid)
theorem source_view {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (z:TBank→List Bool) (word:List (ColumnToken B N)) (t:ℕ) (m:List Bool)
    (hSource:∀q,z (.initial (.source (DescriptorInitialPair.sources q)))=sourceWords I marks y c g k hR hP hK q)
    (hword:z WeightedPrefixJoin.prefixOwner=PrefixRankAppend.wire (PrefixSelect.ranks word)):
    ∀ q,owners z (List.replicate t false) m (sourceSlot q)=WeightedGreedyRoute.source R C N t
      (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (PrefixRankAppend.wire (PrefixSelect.ranks word)) m q:=by
  intro q
  cases q with
  | empty=>exact hSource .empty
  | tableI=>exact hSource .tableI
  | tableM=>exact hSource .tableM
  | R=>exact hSource (.dim 0)
  | C=>exact hSource (.dim 1)
  | N=>exact hSource (.dim 2)
  | «prefix»=>exact hword
  | _=>rfl
variable {R C N B d:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]
variable {b:Fin d→ℕ} {F:Finset (GridCell (Fin R) (Fin N) Z)} {draw:GridDraw Z b}
omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem encoded_source (X:ℕ) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F draw)
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d':Fin N) (g k t:ℕ) (hg:0<g) (hk:0<k)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d'.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X)
    (order:∀i,List (Z i)) (costMid:Fin d→ℚ) (costLast:ℚ):
    let I:=GridRowColumns G
    let marks:=gridMarks E G
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let wI:=sourceWords I marks y c g k hR hP hK
    let wP:=DescriptorPrefixInput.source I marks y c g k hR hP hK
    let U:=outputP X
    let ok:=decide (0<Jmean B g k I marks ∧ 0<Kmean B k I marks)
    let mid:=GreedyBox.middleMask order (fun i=>Finset.univ.image (draw i))
    let clock:=DescriptorInitialPair.fanPrice wI+priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+
      20*V^2+18*V+14+(4*V+11+DescriptorPrefixInput.fanPrice wP+B*DescriptorPrefixRepeat.roundP X U)+1+
      greedyBound R C N B t mid.length+2
    ∃ n≤clock,∃ s:WeightedTrialMask.Bank→List Bool,
      Ticks (TM2.step (machine g k)) n (input wI (wP .remaining) (wP .idx) (wP .den) (List.replicate t false) mid)
        (cfg none (some ok) s) ∧
      (if ok then some (s boxOwner) else none)=
       (checkedCandidate E G (Nat.zero_lt_of_lt a.isLt) B g k t costMid costLast).map
         (fun trial=>Recount.sourceRow (GreedyBox.canonicalOrder order) trial.box):=by
  intro I marks V wI wP U ok mid clock
  have hN:0<N:=Nat.zero_lt_of_lt a.isLt
  obtain ⟨p,hp,z,h,hSource,hword⟩:=WeightedTrialPrefix.encoded_source_preserved X I marks y c i j a d' g k hg hk
     hy hc hi hj ha hd hR hP hK hRX hCX hNX hX
  have h1:=trial_run g k _ z (List.replicate t false) mid ok p h
  change p≤DescriptorInitialPair.fanPrice wI+priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+
      20*V^2+18*V+14+(4*V+11+DescriptorPrefixInput.fanPrice wP+B*DescriptorPrefixRepeat.roundP X U)+1 at hp
  cases hO:ok with
  | false=>
    rw [hO] at h1
    have hneg:¬(0<Jmean B g k I marks ∧ 0<Kmean B k I marks):=of_decide_eq_false hO
    have h2:TM2.step (machine g k) (cfg (some (.branch false)) (some false) (owners z (List.replicate t false) mid))=
        some (cfg none (some false) (owners z (List.replicate t false) mid)):=rfl
    refine ⟨p+1,?_,_,ticks_join h1 (ticks_one h2),?_⟩
    · unfold clock;omega
    · rw [WeightedCheckedBox.checked_none E G hN g k t costMid costLast hneg];rfl
  | true=>
    rw [hO] at h1
    have hpos:0<Jmean B g k I marks ∧ 0<Kmean B k I marks:=of_decide_eq_true hO
    change (if ok then _ else _) at hword
    rw [hO] at hword
    obtain ⟨word,hLen,hChoice,hPrefix⟩:=hword
    let middle:=fun i=>Finset.univ.image (draw i)
    let w:=WeightedGreedyRoute.source R C N t (DenseRowRead.dense I) (DenseRowRead.markedDense I marks)
        (PrefixRankAppend.wire (PrefixSelect.ranks word)) mid
    have hView:=source_view I marks y c g k hR hP hK z word t mid hSource hPrefix
    obtain ⟨q,hq,u,r,hu,hout⟩:=WeightedGreedyPrepared.encoded_source I marks hN word hLen t order middle
    obtain ⟨s,hs,hBox⟩:=greedy_run g k z (List.replicate t false) mid w u r q hView hu
    have hbound:=WeightedGreedyRoute.price_bound I marks word hLen t mid
    change q≤WeightedGreedyRoute.fanPrice w+GreedyBox.price R C N t (PrefixSelect.ranks word) mid.length+1 at hq
    have hbound':q≤greedyBound R C N B t mid.length:=hq.trans hbound
    refine ⟨p+(q+2),?_,s,ticks_join h1 hs,?_⟩
    · unfold clock;omega
    · have he:=WeightedCheckedBox.box_mask E G hN g k t hg hk costMid costLast word hpos hChoice order
      rw [he]
      exact congrArg some (hBox.trans hout)
end SharpSparseBases.Algorithm.Binary.WeightedTrialMask
