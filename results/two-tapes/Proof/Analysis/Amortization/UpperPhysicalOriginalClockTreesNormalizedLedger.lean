module
public import UpperPhysicalClockTreeOriginalNodesRealDebit
public import UpperPhysicalClockTreeExponentInvoice
public import WindowTexActualEpochOriginalSampleCore
public import NormalizedCanonicalGapDyadicPrefix
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Schedule
open TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The canonical energy of one actual physical census node is the
literal original child-block contrast averaged over its genuine
scheduled width, with the one shared source-motion sample. -/
noncomputable def texOriginalNodeCanonicalEnergy {k : Nat}
    (sample : Nat→Fin k→ℝ) (width arityAt : Nat→Nat) (node : TexOriginalClockNode) : ℝ :=
  let m := width (node.level+1)
  let B := arityAt node.level
  let d (a : Nat) (i : Fin k) : ℝ :=
    (Finset.range m).sum (fun t=>sample ((node.row*B+a)*m+t) i)
  let μ (i : Fin k) : ℝ := (Finset.range B).sum (fun a=>d a i)/(B:ℝ)
  ((Finset.range B).sum (fun a=>
    (Finset.univ : Finset (Fin k)).sum (fun i=>(d a i-μ i)^2)))/(m:ℝ)

theorem texOriginalNodeCanonicalEnergyNonneg {k : Nat}
    (sample : Nat→Fin k→ℝ) (width arityAt : Nat→Nat) (node : TexOriginalClockNode) :
    0≤texOriginalNodeCanonicalEnergy sample width arityAt node := by
  unfold texOriginalNodeCanonicalEnergy
  dsimp only
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro i _
    exact sq_nonneg _
  · exact Nat.cast_nonneg _

/-- The existing normalized canonical theorem applied to the
actual measured ClockTree census, rather than an arbitrary set/tag
array. The only execution inputs are the actual per-epoch measured
tree Fits, its genuine scheduled shape, the same-run boundary bill,
and the actual failed-node strict physical contrast expressed in the
source sample (from texEpochActualChildDisplacementMatchesSamples
and texEpochActualFailureMatchesCanonicalGap). The normalized ledger
is derived, not an additional physical premise. -/
theorem texOriginalActualClockTreesNormalizedCanonicalLedger :
    let s (j : Nat) : Nat→Nat :=
      Nat.rec (motive := fun _=>Nat) j (fun _ x=>x-decrement x)
    ∃ H : Nat→Nat,
      (∀ j,H j≤j ∧ s j 0=j ∧ s j (H j)=0 ∧
        (∀ l<H j,0<s j l ∧ s j (l+1)+decrement (s j l)=s j l) ∧
        (∀ l≤H j,(2:Nat)^(j-s j l)*2^(s j l)=2^j) ∧
        (∀ l<H j,(2:Nat)^(j-s j (l+1))=2^(j-s j l)*arity (s j l)) ∧
        (2:Nat)^(j-s j (H j))=2^j) ∧
      ∃ J : Nat,2^25≤J ∧
      ∀ (S T k g C : Nat) (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
        (tree : Nat→ClockTree) (cost : Nat→Nat),
        2^S≤T →
        (∀ j,J≤j→j≤S→ClockTree.TexExponentInvoice C j (tree j)) →
        (∀ j,J≤j→j≤S→cost j≤(tree j).elapsed+C*2^j) →
        (∀ j,J≤j→j≤S→∀ node∈(tree j).texOriginalNodes,node.failed=true →
          let m := (2:Nat)^(s j (node.level+1))
          let B := arity (s j node.level)
          let d (a : Nat) (u : Fin k) : ℝ :=
            (Finset.range m).sum (fun t=>texEpochOriginalSourceSample source (epochTotal j) ((node.row*B+a)*m+t) u)
          ∃ (r : Nat) (u : Fin k),2≤r ∧ r<B ∧
            (m:ℝ) < |(Finset.range r).sum (fun a=>d a u)-(r:ℝ)*d 0 u|) →
        (Nat.log 2 S:ℝ)*(Finset.range (S+1)).sum (fun j=>(cost j:ℝ)) ≤
          (Nat.log 2 S:ℝ)*(Finset.range (S+1)).sum (fun j=>if j<J then (cost j:ℝ) else 0)+
          2*((C:ℝ)*(14+256*(k:ℝ)))*(T:ℝ)*(S:ℝ) := by
  let s (j : Nat) : Nat→Nat :=
    Nat.rec (motive := fun _=>Nat) j (fun _ x=>x-decrement x)
  obtain ⟨H,hCert,J,hJ,hBound⟩ := normalizedCanonicalGapDyadicPrefix (ι:=TexOriginalClockNode)
  refine ⟨H,hCert,J,hJ,?_⟩
  intro S T k g C source tree cost hT actualTrees invoice failedGap
  have both (j : Nat) (hjJ : J≤j) (hjS : j≤S) :=
    (actualTrees j hjJ hjS).toWholeEpochScheduledFit (H j) (s j)
      (hCert j).2.1 (hCert j).2.2.1 (hCert j).2.2.2.1
  let fits (j : Nat) (hjJ : J≤j) (hjS : j≤S) := (both j hjJ hjS).1
  let shape (j : Nat) (hjJ : J≤j) (hjS : j≤S) := (both j hjJ hjS).2
  let nodes (j : Nat) := (tree j).texOriginalNodes
  let level (_ : Nat) (i : TexOriginalClockNode) := i.level
  let tag (_ : Nat) := texOriginalClockNodeTag
  let sample (j : Nat) (t : Nat) (i : Fin k) := texEpochOriginalSourceSample source (epochTotal j) t i
  let failed (_ : Nat) (i : TexOriginalClockNode) := i.failed
  let energy (j : Nat) (i : TexOriginalClockNode) :=
    texOriginalNodeCanonicalEnergy (sample j) (fun l=>2^(s j l)) (fun l=>arity (s j l)) i
  have rootRows (j : Nat) : 0<(2:Nat)^(j-s j 0) := Nat.pow_pos (by decide)
  have rowsRecur (j : Nat) :
      ∀ l<H j,(2:Nat)^(j-s j (l+1))=2^(j-s j l)*arity (s j l) :=
    (hCert j).2.2.2.2.2.1
  refine hBound S T k cost nodes level tag sample failed energy (C:ℝ) (Nat.cast_nonneg _) hT ?_ ?_ ?_
  · intro j hjJ hjS node member
    have geometry := (shape j hjJ hjS).texOriginalNodesTagAndGeometry
      (rows:=fun l=>2^(j-s j l)) (rootRows j) (rowsRecur j)
    exact ⟨(geometry.2 node member).1,texOriginalNodeCanonicalEnergyNonneg _ _ _ _⟩
  · intro j hjJ hjS
    have geometry := (shape j hjJ hjS).texOriginalNodesTagAndGeometry
      (rows:=fun l=>2^(j-s j l)) (rootRows j) (rowsRecur j)
    refine ⟨geometry.1,?_ ,?_⟩
    · intro t ht i
      exact texEpochOriginalSourceSampleSquareLeOne source (epochTotal j) t i
    · intro node member
      refine ⟨rfl,(geometry.2 node member).2.1,?_⟩
      exact le_rfl
  · intro j hjJ hjS
    constructor
    · intro node member hfail
      exact ⟨rfl,failedGap j hjJ hjS node member hfail⟩
    · have rootCost := ClockTree.elapsed_le_invoice (fits j hjJ hjS)
      have physical : cost j≤C*((H j+2)*2^j+(tree j).debit) := calc
        _ ≤ (tree j).elapsed+C*2^j := invoice j hjJ hjS
        _ ≤ C*((H j+1)*2^j+(tree j).debit)+C*2^j := Nat.add_le_add_right rootCost _
        _ = _ := by ring
      have casted : (cost j:ℝ)≤((C*((H j+2)*2^j+(tree j).debit):Nat):ℝ) := Nat.cast_le.mpr physical
      have debit := (shape j hjJ hjS).texOriginalNodesRealDebit
        (rows:=fun l=>2^(j-s j l)) (rootRows j) (rowsRecur j)
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at casted
      rw [debit,mul_comm ((H j:ℝ)+2)] at casted
      exact casted

end TwoTapes.Schedule
