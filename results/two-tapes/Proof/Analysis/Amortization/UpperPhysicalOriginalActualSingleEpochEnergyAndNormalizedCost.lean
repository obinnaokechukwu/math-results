module
public import UpperPhysicalOriginalClockTreesNormalizedLedger
public import UpperPhysicalClockTreeActualFailureObservation
public import UpperPhysicalOriginalStrictFailedDebitOrZero
public import CanonicalFiniteDyadicSchedule
public import CanonicalTaggedEnergy
public import ChildFirstPrefixGap
public import EventualInternalDepthNat
public import NormalizedEpochAccounting
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Schedule
open TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- One complete actual epoch, in the manuscript's explicit
normalized arithmetic convention. Its only execution premises
are the genuine same-source exponent certificate and measured
epoch boundary overhead. The schedule, actual internal nodes,
tags, energies, strict debit and largest actual arity are all
derived from that same tree/source. No separate sampled motion,
arbitrary energy probabilities or assumed completed cost bound.
The historical telescope and normalized epoch arithmetic are
reused exactly. -/
theorem texOriginalActualSingleEpochEnergyAndNormalizedCost :
    ∃ J : Nat,2^25≤J ∧
    ∀ (S k g C cost : Nat)
      (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
      (tree : ClockTree),
      J≤S →
      ClockTree.TexActualExponentCertificate source (epochTotal S) C S 0 tree →
      cost≤tree.elapsed+C*2^S →
      let s : Nat→Nat := Nat.rec (motive := fun _=>Nat) S (fun _ x=>x-decrement x)
      let nodes := tree.texOriginalNodes
      let energy := texOriginalNodeCanonicalEnergy (texEpochOriginalSourceSample source (epochTotal S))
        (fun l=>2^(s l)) (fun l=>arity (s l))
      let Bstar := nodes.sup TexOriginalClockNode.arity
      ∃ H : Nat,H≤S ∧ s H=0 ∧
        nodes.sum energy≤(k:ℝ)*((2^S:Nat):ℝ) ∧
        (∀ node∈nodes,node.failed=true→
          ((arity (s node.level)*2^(s node.level):Nat):ℝ)<
            ((arity (s node.level)^4:Nat):ℝ)*energy node) ∧
        ((∃ node∈nodes,node.failed=true)→
          (tree.debit:ℝ)<((Bstar^4:Nat):ℝ)*nodes.sum energy) ∧
        ((∀ node∈nodes,node.failed=false)→tree.debit=0) ∧
        ((Nat.log 2 S+1:Nat):ℝ)*(cost:ℝ)≤(C:ℝ)*(14+256*(k:ℝ))*((2^S:Nat):ℝ)*(S:ℝ) := by
  obtain ⟨S₀,_small,depth⟩ := eventualInternalDepthNat
  let J := max (2^25) S₀
  refine ⟨J,Nat.le_max_left _ _,?_⟩
  intro S k g C cost source tree hJ actual boundary
  let s (l : Nat) := Nat.rec (motive := fun _=>Nat) S (fun _ x=>x-decrement x) l
  let nodes := tree.texOriginalNodes
  let sample := texEpochOriginalSourceSample source (epochTotal S)
  let energy := texOriginalNodeCanonicalEnergy sample (fun l=>2^(s l)) (fun l=>arity (s l))
  let Bstar := nodes.sup TexOriginalClockNode.arity
  obtain ⟨H,hH,start,terminal,step,_widths,rowRecur,_endRows⟩ := canonicalFiniteDyadicSchedule S
  have both := actual.invoice.toWholeEpochScheduledFit H s start terminal step
  have fit := both.1
  have shape := both.2
  let rows := fun l=> (2:Nat)^(S-s l)
  have rootRows : 0<rows 0 := Nat.pow_pos (by decide)
  have geometry := shape.texOriginalNodesTagAndGeometry (rows:=rows) rootRows rowRecur
  have nonneg (node : TexOriginalClockNode) (_member : node∈nodes) : 0≤energy node :=
    texOriginalNodeCanonicalEnergyNonneg _ _ _ _
  have totalEnergy : nodes.sum energy≤(k:ℝ)*((2^S:Nat):ℝ) := by
    refine canonicalTaggedEnergy_le nodes texOriginalClockNodeTag energy S k ((2:Nat)^S) H sample
      le_rfl (fun t _ i=>texEpochOriginalSourceSampleSquareLeOne source (epochTotal S) t i)
      (fun t lo hi _=>False.elim ((Nat.not_lt_of_ge lo) hi)) geometry.1 terminal
      (fun l hl=>(step l hl).1) ?_
    intro node member
    have geom := geometry.2 node member
    exact ⟨geom.1,geom.2.1,le_rfl⟩
  let debit (node : TexOriginalClockNode) : ℝ :=
    ((arity (s node.level)*2^(s node.level):Nat):ℝ)
  let weight (node : TexOriginalClockNode) : ℝ :=
    ((arity (s node.level)^4:Nat):ℝ)
  have localStrict : ∀ node∈nodes,node.failed=true→debit node<weight node*energy node := by
    intro node member failed
    let l := node.level
    let B := arity (s l)
    let m := (2:Nat)^(s (l+1))
    let d (a : Nat) (i : Fin k) : ℝ :=
      (Finset.range m).sum (fun t=>sample ((node.row*B+a)*m+t) i)
    have early : l<H := (geometry.2 node member).1
    have exp : s l=decrement (s l)+s (l+1) :=
      (step l early).2.symm.trans (Nat.add_comm _ _)
    have width : (2:Nat)^(s l)=B*m := by
      calc
        _ = 2^(decrement (s l)+s (l+1)) := congrArg (fun n : Nat=>(2:Nat)^n) exp
        _ = _ := Nat.pow_add 2 _ _
    have gap := actual.failure.toCanonicalCensusGap H 0 s [] (Nat.zero_le _) start terminal step node
      (List.mem_toFinset.mp member) failed
    obtain ⟨r,i,first,rB,contrast⟩ := gap
    have strict := TwoTapes.childFirstPrefixGap B r k (m:ℝ) d i
      (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2))) (by omega) rB contrast
    have castDebit : ((B*2^(s l):Nat):ℝ)=(B:ℝ)^2*(m:ℝ) := by
      rw [width]
      simp only [Nat.cast_mul,pow_two,mul_assoc]
    have castWeight : ((B^4:Nat):ℝ)=(B:ℝ)^4 := Nat.cast_pow B 4
    change ((B*2^(s l):Nat):ℝ)<((B^4:Nat):ℝ)*energy node
    rw [castDebit,castWeight]
    exact strict
  have debitEq := shape.texOriginalNodesRealDebit (rows:=rows) rootRows rowRecur
  have weightCap : ∀ node∈nodes,weight node≤((Bstar^4:Nat):ℝ) := by
    intro node member
    have actualArity : node.arity=arity (s node.level) := (geometry.2 node member).2.2.2
    have maxArity : node.arity≤Bstar := Finset.le_sup member
    have cap : arity (s node.level)≤Bstar := by rw [←actualArity]; exact maxArity
    exact Nat.cast_le.mpr (Nat.pow_le_pow_left cap 4)
  have strictSum := texStrictFailedDebitOrZero nodes TexOriginalClockNode.failed debit energy weight
    ((Bstar^4:Nat):ℝ) nonneg (Nat.cast_nonneg _) weightCap localStrict
  have someFailure : (∃ node∈nodes,node.failed=true)→
      (tree.debit:ℝ)<((Bstar^4:Nat):ℝ)*nodes.sum energy := by
    intro h
    rw [debitEq]
    exact strictSum.1 h
  have noFailure : (∀ node∈nodes,node.failed=false)→tree.debit=0 := by
    intro h
    have z : (tree.debit:ℝ)=0 := by
      rw [debitEq]
      exact strictSum.2 h
    exact_mod_cast z
  have depthCut : S₀≤S := (Nat.le_max_right (2^25) S₀).trans hJ
  have height : (Nat.log 2 S+1)*H≤12*S := by
    rw [Nat.mul_comm (Nat.log 2 S+1) H]
    exact depth S H s depthCut start terminal step
  have below : ∀ l,s l≤S := by
    intro l
    induction l with
    | zero => exact Nat.le_of_eq start
    | succ l ih =>
      change s l-decrement (s l)≤S
      exact (Nat.sub_le _ _).trans ih
  have rootClock := ClockTree.elapsed_le_invoice fit
  have actualCost : cost≤C*((H+2)*2^S+tree.debit) := calc
    _ ≤ tree.elapsed+C*2^S := boundary
    _ ≤ C*((H+1)*2^S+tree.debit)+C*2^S := Nat.add_le_add_right rootClock _
    _ = _ := by ring
  have castCost : (cost:ℝ)≤((C*((H+2)*2^S+tree.debit):Nat):ℝ) := Nat.cast_le.mpr actualCost
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at castCost
  rw [debitEq,mul_comm ((H:ℝ)+2)] at castCost
  have normalized := TwoTapes.normalizedEpochAccounting S (2^S) H k cost (C:ℝ)
    nodes (fun node=>s node.level) (fun node=>2^(s node.level)) TexOriginalClockNode.failed energy
    ((Nat.le_max_left (2^25) S₀).trans hJ) height (Nat.cast_nonneg _)
    (fun node _=>below node.level) nonneg totalEnergy
    (fun node member hf=>(localStrict node member hf).le) castCost
  exact ⟨H,hH,terminal,totalEnergy,localStrict,someFailure,noFailure,normalized⟩

end TwoTapes.Schedule
