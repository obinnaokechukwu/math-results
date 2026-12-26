module
public import WindowTexActualVirtualRunBlockMaterial
public import WindowTexActualEpochOriginalSampleCore
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
public import WindowTexActualSignedFitExitMaterial
public import UpperPhysicalClockTreeActualFailureObservation
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Every successful actual contiguous virtual child run has the
exact source-derived displacement, not only the unit-step bound.
The sample is the already native original energy sample, with exactly
the same source indices and same command's physical move. -/
theorem texActualVirtualRunSourceMotionSumMaterial {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (n start : Nat) (entry finish : TexActualVirtualRecordMaterial k g)
    (rows : List (Fin k→Fin g))
    (actual : texActualVirtualRun source n start entry=some (finish,rows))
    (lane : Fin k) :
    (finish.head lane : ℝ)=(entry.head lane : ℝ)+
      (Finset.range n).sum (fun t=>texEpochOriginalSourceSample source start t lane) := by
  induction n generalizing start entry finish rows with
  | zero =>
    have same : (entry,([] : List (Fin k→Fin g)))=(finish,rows) := Option.some.inj actual
    have cfg : entry=finish := congrArg Prod.fst same
    subst finish
    simp
  | succ n ih =>
    cases available : source start with
    | none => simp [texActualVirtualRun,available] at actual
    | some cmd =>
      let next := texActualVirtualRound entry cmd
      cases suffix : texActualVirtualRun source n (start+1) next with
      | none => simp [texActualVirtualRun,available,next,suffix] at actual
      | some pair =>
        obtain ⟨last,tail⟩:=pair
        have same : (last,texActualVirtualPreReport entry::tail)=(finish,rows) := by
          apply Option.some.inj
          simpa only [texActualVirtualRun,available,next,suffix,Option.map_some] using actual
        have cfg : last=finish := congrArg Prod.fst same
        subst finish
        have rest:=ih (start+1) next last tail suffix
        have one : (next.head lane:ℝ)=(entry.head lane:ℝ)+texEpochOriginalSourceSample source start 0 lane := by
          change ((entry.head lane+(cmd lane).2.offset:Int):ℝ)=_
          rw [Int.cast_add]
          unfold texEpochOriginalSourceSample texEpochOriginalSourceMotion
          rw [Nat.add_zero,available]
          have move : (cmd lane).2.offset=(texUnitMotionFromOriginal (cmd lane).2).delta := by
            cases (cmd lane).2 <;> rfl
          rw [move]
        have shift :
            (Finset.range n).sum (fun t=>texEpochOriginalSourceSample source (start+1) t lane)=
              (Finset.range n).sum (fun t=>texEpochOriginalSourceSample source start (t+1) lane) := by
          apply Finset.sum_congr rfl
          intro t _
          unfold texEpochOriginalSourceSample
          rw [Nat.add_assoc,Nat.add_comm 1 t]
        rw [rest,one,shift,Finset.sum_range_succ']
        ring

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- One actual moving child fails a measured fit: its logical head
lies outside the next shifted radius, as certified by the native
same-run physical detector once its real restored chart is established.
Here the accepted contiguous virtual child runs supply the exact
energy sample, so no displacement identity or event weight is an
additional assumption.  The first-child actual signed length and the
actual prior-center invariant are precisely the paper's prediction. -/
theorem texActualDetectorFailureNodeGapFromSourceRuns {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (epochStart exponent row : Nat)
    (states : Nat→TexActualVirtualRecordMaterial k g)
    (center : Fin k→Int) (reverse : Fin k→Bool) (used : Fin k→Nat)
    (a : Nat) (ha : 1≤a) (notLast : a+1<TwoTapes.Schedule.arity exponent) :
    let m := (2:Nat)^(exponent-TwoTapes.Schedule.decrement exponent)
    let B := TwoTapes.Schedule.arity exponent
    (∀ child<a+1,∃ reports : List (Fin k→Fin g),
      texActualVirtualRun source m (epochStart+(row*B+child)*m) (states child)=some (states (child+1),reports)) →
    (∀ j,(if reverse j then -Int.ofNat (used j) else Int.ofNat (used j))=
      (states 1).head j-(states 0).head j) →
    (∀ j,center j=(states 1).head j+Int.ofNat (a-1)*((states 1).head j-(states 0).head j)) →
    (∃ j : Fin k,¬(texActualSignedShiftedCenterMaterial center reverse used j-Int.ofNat m≤(states (a+1)).head j ∧
      (states (a+1)).head j≤texActualSignedShiftedCenterMaterial center reverse used j+Int.ofNat m)) →
    TwoTapes.Schedule.TexOriginalPhysicalNodeGap source epochStart exponent row := by
  intro m B actual signedFirst priorCenter outside
  let d (child : Nat) (lane : Fin k) : ℝ :=
    (Finset.range m).sum (fun t=>texEpochOriginalSourceSample source epochStart ((row*B+child)*m+t) lane)
  have displacement (child : Nat) (hc : child<a+1) (lane : Fin k) :
      ((states (child+1)).head lane:ℝ)-((states child).head lane:ℝ)=d child lane := by
    obtain ⟨reports,run⟩:=actual child hc
    have motion := texActualVirtualRunSourceMotionSumMaterial source m (epochStart+(row*B+child)*m)
      (states child) (states (child+1)) reports run lane
    have same :
        (Finset.range m).sum (fun t=>texEpochOriginalSourceSample source (epochStart+(row*B+child)*m) t lane)=d child lane := by
      unfold d
      apply Finset.sum_congr rfl
      intro t _
      unfold texEpochOriginalSourceSample
      rw [Nat.add_assoc]
    rw [same] at motion
    rw [motion]
    ring
  obtain ⟨lane,bad⟩:=outside
  have gap : (m:ℝ)<abs (((states (a+1)).head lane:ℝ)-((texActualSignedShiftedCenterMaterial center reverse used lane:Int):ℝ)) := by
    refine lt_of_not_ge ?_
    intro close
    obtain ⟨lo,hi⟩ := abs_le.mp close
    have lr : ((texActualSignedShiftedCenterMaterial center reverse used lane:Int):ℝ)-(m:ℝ)≤
        ((states (a+1)).head lane:ℝ) := by
      calc
        ((texActualSignedShiftedCenterMaterial center reverse used lane:Int):ℝ)-(m:ℝ) =
            -(m:ℝ)+((texActualSignedShiftedCenterMaterial center reverse used lane:Int):ℝ) := by ring
        _ ≤ ((states (a+1)).head lane:ℝ) := le_sub_iff_add_le.mp lo
    have ur : ((states (a+1)).head lane:ℝ)≤
        ((texActualSignedShiftedCenterMaterial center reverse used lane:Int):ℝ)+(m:ℝ) := by
      calc
        ((states (a+1)).head lane:ℝ) ≤ (m:ℝ)+((texActualSignedShiftedCenterMaterial center reverse used lane:Int):ℝ) :=
          sub_le_iff_le_add.mp hi
        _ = ((texActualSignedShiftedCenterMaterial center reverse used lane:Int):ℝ)+(m:ℝ) := add_comm _ _
    have castM : ((Int.ofNat m:Int):ℝ)=(m:ℝ) := by
      change ((m:Int):ℝ)=(m:ℝ)
      exact Int.cast_natCast m
    apply bad
    constructor
    · have h : (((texActualSignedShiftedCenterMaterial center reverse used lane-Int.ofNat m):Int):ℝ)≤
          ((states (a+1)).head lane:ℝ) := by simpa only [Int.cast_sub,castM] using lr
      exact_mod_cast h
    · have h : ((states (a+1)).head lane:ℝ)≤
          (((texActualSignedShiftedCenterMaterial center reverse used lane+Int.ofNat m):Int):ℝ) := by
        simpa only [Int.cast_add,castM] using ur
      exact_mod_cast h
  have shift : texActualSignedShiftedCenterMaterial center reverse used lane=
      center lane+(if reverse lane then -Int.ofNat (used lane) else Int.ofNat (used lane)) := by
    unfold texActualSignedShiftedCenterMaterial
    cases reverse lane <;> simp [Int.sub_eq_add_neg]
  have count : Int.ofNat (a+1)=Int.ofNat (a-1)+2 := by
    change ((a+1:Nat):Int)=((a-1:Nat):Int)+2
    omega
  have prediction : texActualSignedShiftedCenterMaterial center reverse used lane=
      (states 0).head lane+Int.ofNat (a+1)*((states 1).head lane-(states 0).head lane) := by
    rw [shift,signedFirst lane,priorCenter lane,count]
    ring
  have first := displacement 0 (by omega) lane
  have predictedReal :
      ((texActualSignedShiftedCenterMaterial center reverse used lane:Int):ℝ)=
        ((states 0).head lane:ℝ)+((a+1:Nat):ℝ)*d 0 lane := by
    have castA : ((Int.ofNat (a+1):Int):ℝ)=((a+1:Nat):ℝ) := by
      change (((a+1:Nat):Int):ℝ)=((a+1:Nat):ℝ)
      exact Int.cast_natCast (a+1)
    rw [prediction,Int.cast_add,Int.cast_mul,castA,Int.cast_sub,first]
  have sumHeads (j : Nat) (hj : j≤a+1) :
      (Finset.range j).sum (fun i=>d i lane)=((states j).head lane:ℝ)-((states 0).head lane:ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,ih (by omega),←displacement j (by omega) lane]
      ring
  unfold TwoTapes.Schedule.TexOriginalPhysicalNodeGap
  dsimp only
  refine ⟨a+1,lane,by omega,notLast,?_⟩
  change (m:ℝ)<abs ((Finset.range (a+1)).sum (fun i=>d i lane)-((a+1:Nat):ℝ)*d 0 lane)
  rw [sumHeads (a+1) le_rfl]
  rw [predictedReal] at gap
  have rearrange :
      ((states (a+1)).head lane:ℝ)-(((states 0).head lane:ℝ)+((a+1:Nat):ℝ)*d 0 lane)=
        ((states (a+1)).head lane:ℝ)-((states 0).head lane:ℝ)-((a+1:Nat):ℝ)*d 0 lane := by ring
  rw [rearrange] at gap
  exact gap

end TwoTapes.Physical.Preparation
