module
public import SharpSparseBases.AlgorithmMachineWeightedTrialQueue
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedTrialQueue
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open SharpSparseBases.Algorithm WeightedGreedy
open DescriptorCanonicalRanks DescriptorCandidateCycle
open DescriptorInitialPair (sourceWords priceJ priceK)
open WeightedGreedyRoute (greedyBound)
variable {R C N B d:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]
variable {b:Fin d→ℕ} {F:Finset (GridCell (Fin R) (Fin N) Z)} {draw:GridDraw Z b}
omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem label_length (order:∀i,List (Z i)) (mid:∀i,Finset (Z i)):
    (GreedyBox.canonicalOrder (R:=R) (N:=N) order).length=R+(GreedyBox.middleMask order mid).length+N:=by
  simp [GreedyBox.canonicalOrder,GreedyBox.middleMask,List.length_flatten,List.map_ofFn,List.length_ofFn,Function.comp_def,Nat.add_assoc]
omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem encoded_source (X:ℕ) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F draw)
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d':Fin N) (g k t:ℕ) (hg:0<g) (hk:0<k)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d'.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X)
    (order:∀i,List (Z i)) (costMid:Fin d→ℚ) (costLast:ℚ) (out:List Bool):
    let I:=GridRowColumns G
    let marks:=gridMarks E G
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let wI:=sourceWords I marks y c g k hR hP hK
    let wP:=DescriptorPrefixInput.source I marks y c g k hR hP hK
    let U:=outputP X
    let mid:=GreedyBox.middleMask order (fun i=>Finset.univ.image (draw i))
    let clock:=DescriptorInitialPair.fanPrice wI+priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+
      20*V^2+18*V+14+(4*V+11+DescriptorPrefixInput.fanPrice wP+B*DescriptorPrefixRepeat.roundP X U)+1+
      greedyBound R C N B t mid.length+2+3*(R+mid.length+N)+8
    let trial:=checkedCandidate E G (Nat.zero_lt_of_lt a.isLt) B g k t costMid costLast
    let result:=match trial with
      | none=>out
      | some a=>true::FieldParse.wire (Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)++out
    ∃ n≤clock,∃ s:TBank→List Bool,
      Ticks (TM2.step (machine g k)) n
        (cfg (some (.trial (.trial (.initial (.fan DescriptorInitialPair.fanStart))))) none
          (WeightedTrialMask.input wI (wP .remaining) (wP .idx) (wP .den) (List.replicate t false) mid).stk out)
        (cfg none none s result):=by
  intro I marks V wI wP U mid clock trial result
  let ok:=decide (0<Jmean B g k I marks∧0<Kmean B k I marks)
  obtain ⟨n,hn,z,h,he⟩:=WeightedTrialMask.encoded_source X E G y c i j a d' g k t hg hk
    hy hc hi hj ha hd hR hP hK hRX hCX hNX hX order costMid costLast
  have h1:=trial_run g k _ z out ok n h
  change n≤DescriptorInitialPair.fanPrice wI+priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+
      20*V^2+18*V+14+(4*V+11+DescriptorPrefixInput.fanPrice wP+B*DescriptorPrefixRepeat.roundP X U)+1+
      greedyBound R C N B t mid.length+2 at hn
  change (if ok then some (z WeightedTrialMask.boxOwner) else none)=trial.map _ at he
  cases hO:ok with
  | false=>
    rw [hO] at h1 he
    have hnil:trial=none:=by
      cases ht:trial with
      | none=>rfl
      | some a=>
        rw [ht] at he
        have e:(none:Option (List Bool))=some (Recount.sourceRow (GreedyBox.canonicalOrder order) a.box):=he
        cases e
    have h2:TM2.step (machine g k) (cfg (some (.branch false)) (some false) z out)=some (cfg none none z out):=rfl
    have hresult:result=out:=by unfold result;rw [hnil]
    refine ⟨n+1,?_,z,?_⟩
    · unfold clock;omega
    · rw [hresult];exact ticks_join h1 (ticks_one h2)
  | true=>
    rw [hO] at h1 he
    cases ht:trial with
    | none=>
      rw [ht] at he
      have e:some (z WeightedTrialMask.boxOwner)=(none:Option (List Bool)):=he
      cases e
    | some a=>
      rw [ht] at he
      have he':z WeightedTrialMask.boxOwner=Recount.sourceRow (GreedyBox.canonicalOrder order) a.box:=Option.some.inj he
      have hLen:(z WeightedTrialMask.boxOwner).length=R+mid.length+N:=by
        rw [he']
        unfold Recount.sourceRow
        rw [List.length_map,label_length order (fun i=>Finset.univ.image (draw i))]
      have h2:=emit_run g k z out
      change Ticks (TM2.step (machine g k)) (3*(z WeightedTrialMask.boxOwner).length+8)
        (cfg (some (.branch true)) (some true) z out)
        (cfg none none (Function.update z WeightedTrialMask.boxOwner []) (true::FieldParse.wire (z WeightedTrialMask.boxOwner)++out)) at h2
      rw [hLen] at h2
      have hr:result=true::FieldParse.wire (z WeightedTrialMask.boxOwner)++out:=by unfold result;rw [ht,he']
      refine ⟨n+(3*(R+mid.length+N)+8),?_,Function.update z WeightedTrialMask.boxOwner [],?_⟩
      · unfold clock;omega
      · rw [hr];exact ticks_join h1 h2
end SharpSparseBases.Algorithm.Binary.WeightedTrialQueue
