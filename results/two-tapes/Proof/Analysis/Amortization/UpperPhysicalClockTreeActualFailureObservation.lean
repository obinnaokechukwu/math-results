module
public import UpperPhysicalClockTreeExponentInvoice
public import WindowTexActualEpochOriginalSampleCore
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace TwoTapes.Schedule
open TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The literal strict failure contrast for one genuine physical
node, in its exact original source coordinates. The physical
scanner determines fail/success; this predicate is charged only
when its genuine observed flag is true. -/
def TexOriginalPhysicalNodeGap {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (epochStart exponent row : Nat) : Prop :=
  let m := (2:Nat)^(exponent-decrement exponent)
  let B := arity exponent
  let d (a : Nat) (u : Fin k) : ℝ :=
    (Finset.range m).sum (fun t=>texEpochOriginalSourceSample source epochStart ((row*B+a)*m+t) u)
  ∃ (r : Nat) (u : Fin k),2≤r ∧ r<B ∧
    (m:ℝ) < |(Finset.range r).sum (fun a=>d a u)-(r:ℝ)*d 0 u|

/-- Actual strict observations are attached to the same genuine
exponent-indexed physical tree and ordered child intervals. The
physical recursion supplies only its node-local failed contrast
and true recursive children. No separate arbitrary failed event
set, energy values or tag map is required. -/
inductive ClockTree.TexFailureObservation {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (epochStart : Nat) :
    Nat→Nat→ClockTree→Prop
  | unit (row u v : Nat) : TexFailureObservation source epochStart 0 row (.leaf u v)
  | positive (exponent row u v : Nat) (failed : Bool) (kids : Fin (arity exponent)→ClockTree)
      (exponentPos : 0<exponent)
      (gap : failed=true→TexOriginalPhysicalNodeGap source epochStart exponent row)
      (children : ∀ j : Fin (arity exponent),TexFailureObservation source epochStart (exponent-decrement exponent)
        (row*arity exponent+j.val) (kids j)) :
      TexFailureObservation source epochStart exponent row (.fork u v (2^exponent) (arity exponent) failed kids)

structure ClockTree.TexActualExponentCertificate {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (epochStart C exponent row : Nat) (tree : ClockTree) : Prop where
  invoice : ClockTree.TexExponentInvoice C exponent tree
  failure : ClockTree.TexFailureObservation source epochStart exponent row tree

/-- The actual node-local failure observations transport through the
exact census to all its canonical finite nodes. This is the same
tree's recursive observation, not a second list of failure events. -/
theorem ClockTree.TexFailureObservation.toCanonicalCensusGap
    {k g : Nat} {source : CommandSchedule (OriginalPaperParallelAction k (Fin g))}
    {epochStart exponent row : Nat} {tree : ClockTree}
    (actual : ClockTree.TexFailureObservation source epochStart exponent row tree) :
    ∀ (H level : Nat) (s : Nat→Nat) (path : List Nat),
      level≤H → s level=exponent → s H=0 →
      (∀ l<H,0<s l ∧ s (l+1)+decrement (s l)=s l) →
      ∀ node∈tree.texOriginalNodeRows path level row,node.failed=true →
        let m := (2:Nat)^(s (node.level+1))
        let B := arity (s node.level)
        let d (a : Nat) (u : Fin k) : ℝ :=
          (Finset.range m).sum (fun t=>texEpochOriginalSourceSample source epochStart ((node.row*B+a)*m+t) u)
        ∃ (r : Nat) (u : Fin k),2≤r ∧ r<B ∧
          (m:ℝ) < |(Finset.range r).sum (fun a=>d a u)-(r:ℝ)*d 0 u| := by
  induction actual with
  | unit row u v =>
    intro H level s path leH same terminal schedule node mem
    simp [ClockTree.texOriginalNodeRows] at mem
  | positive exponent row u v failed kids exponentPos gap children ih =>
    intro H level s path leH same terminal schedule node mem isFailed
    have early : level<H := by
      by_cases endLevel : level=H
      · rw [endLevel,terminal] at same
        omega
      · omega
    have next : s (level+1)=exponent-decrement exponent := by
      have h := (schedule level early).2
      rw [same] at h
      omega
    rw [ClockTree.texOriginalNodeRows,List.mem_cons] at mem
    rcases mem with root|later
    · subst node
      have h := gap isFailed
      unfold TexOriginalPhysicalNodeGap at h
      dsimp only at h ⊢
      simpa only [same,next] using h
    · obtain ⟨j,hj,child⟩ := (texClockNodeListsMember _ (arity exponent) node).1 later
      simp only [dite_eq_left hj] at child
      exact ih ⟨j,hj⟩ H (level+1) s (path++[j]) (by omega) next terminal schedule node child isFailed

end TwoTapes.Schedule
