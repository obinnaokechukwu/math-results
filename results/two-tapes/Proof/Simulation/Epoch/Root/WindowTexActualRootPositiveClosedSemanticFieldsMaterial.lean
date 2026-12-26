module
public import WindowTexActualVirtualRunSavedSuffixLocalityMaterial
public import WindowTexActualVirtualExitRelationMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualRootHeaderAtClosingHomeMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Return columns are in the actual opening head coordinates,
not recentered at the final virtual head. A selected physical
B reader for both fields supplies exactly the returned pair. -/
theorem texActualRootReturnedColumnPairMaterial {b k g : Nat}
    (N : Nat) (read : Fin b→Fin k→Fin g×Bool)
    (wordAt : Fin (4*N+1)→Fin b) (input output : TexActualVirtualRecordMaterial k g)
    (chart : TexActualVirtualStationaryColumns N (fun w j=>(read w j).1) (fun w j=>(read w j).2) wordAt input output) :
    ∀ (i : Fin (4*N+1)) j,read (wordAt i) j=
      (output.data j (input.head j-2*Int.ofNat N+Int.ofNat i.val),
        decide (input.head j-2*Int.ofNat N+Int.ofNat i.val=output.head j)) :=by
  intro i j
  have coord : texActualFixedRecordCoordinate input N i.val j=input.head j-2*Int.ofNat N+Int.ofNat i.val:=by
    unfold texActualFixedRecordCoordinate
    rw [show Int.ofNat (2*N)=2*Int.ofNat N from Int.natCast_mul _ _]
    omega
  have fields:=chart i j
  rw [coord] at fields
  exact Prod.ext fields.1 fields.2

/-- From the actual virtual run and the actual physical copied
interval, conclude every permanent virtual symbol and mark,
including untouched addresses. The outside implication is the
real source-driven unit-speed locality, not a guessed endpoint. -/
theorem texActualRootClosedPermanentMaterial {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (N cursor : Nat) (input output : TexActualVirtualRecordMaterial k g)
    (reports : List (Fin k→Fin g))
    (actual : texActualVirtualRun source N cursor input=some (output,reports))
    (before after : Fin k→Int→Fin g×Bool)
    (initial : ∀ j z,before j z=(input.data j z,decide (z=input.head j)))
    (copied : ∀ j,∀ i≤4*N,let z:=input.head j-2*Int.ofNat N+Int.ofNat i;
      after j z=(output.data j z,decide (z=output.head j)))
    (exterior : ∀ j z,z<input.head j-2*Int.ofNat N ∨
      input.head j-2*Int.ofNat N+Int.ofNat (4*N)<z → after j z=before j z) :
    ∀ j z,after j z=(output.data j z,decide (z=output.head j)) :=by
  intro j z
  let left:=input.head j-2*Int.ofNat N
  have cast : Int.ofNat (4*N)=4*Int.ofNat N:=Int.natCast_mul _ _
  have nonneg : 0≤Int.ofNat N:=Int.natCast_nonneg N
  by_cases inside : left≤z ∧ z≤left+Int.ofNat (4*N)
  · let i:=(z-left).toNat
    have castI : Int.ofNat i=z-left:=Int.toNat_of_nonneg (by omega)
    have castCap : Int.ofNat i≤Int.ofNat (4*N):=by
      rw [castI]
      have h:=inside.2
      omega
    have cap : i≤4*N:=Int.ofNat_le.mp castCap
    have addr : left+Int.ofNat i=z:=by rw [castI]; omega
    have h:=copied j i cap
    change after j (left+Int.ofNat i)=(output.data j (left+Int.ofNat i),decide (left+Int.ofNat i=output.head j)) at h
    rwa [addr] at h
  · have outside : z<input.head j-2*Int.ofNat N ∨ input.head j-2*Int.ofNat N+Int.ofNat (4*N)<z:=by
      change z<left ∨ left+Int.ofNat (4*N)<z
      omega
    have far : z<input.head j-Int.ofNat N ∨ input.head j+Int.ofNat N<z:=by
      rcases outside with lo|hi
      · exact Or.inl (by omega)
      · rw [cast] at hi
        exact Or.inr (by omega)
    have bounds:=(texActualVirtualRunLengthAndHeadEnvelope source N cursor input output reports actual).2 j
    have data:=texActualVirtualRunOutsideHeadEnvelopeData source N cursor input output reports actual j z far
    have noBefore : z≠input.head j:=by rcases far with lo|hi <;> omega
    have noAfter : z≠output.head j:=by rcases far with lo|hi <;> omega
    rw [exterior j z outside,initial j z,data,decide_eq_false noBefore,decide_eq_false noAfter]

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The exact measured positive closing copy and untouched
returned B retain the full permanent logical record and the
actual master/header at the next fixed D0. Every input here
comes from the same selected returned receipt/closing cut.
No new root execution or unmeasured future chart is assumed. -/
theorem texActualRootPositiveClosedSemanticFieldsMaterial {a b k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (s cursor : Nat) (positive : 0<s) (Bp D0 : Int) (home : D0=Bp+Int.ofNat s)
    (input output : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g))
    (actual : texActualVirtualRun source (2^s) cursor input=some (output,reports))
    (readA : Fin a→Fin k→Fin g×Bool) (masterLow masterHigh token first last : Fin b→Bool)
    (beforeA afterA : Int→Fin a) (beforeB afterB : Int→Fin b)
    (initial : ∀ z j,readA (beforeA z) j=(input.data j z,decide (z=input.head j)))
    (copied : ∀ j,∀ i≤4*2^s,let z:=input.head j-2*Int.ofNat (2^s)+Int.ofNat i;
      readA (afterA z) j=(output.data j z,decide (z=output.head j)))
    (exterior : ∀ j z,z<input.head j-2*Int.ofNat (2^s) ∨
      input.head j-2*Int.ofNat (2^s)+Int.ofNat (4*2^s)<z → readA (afterA z) j=readA (beforeA z) j)
    (heldB : afterB=beforeB)
    (master : ∀ i<2^s,let w:=beforeB (Bp+Int.ofNat s+Int.ofNat i);masterLow w=decide (i=0)∧masterHigh w=decide (i+1=2^s))
    (header : ∀ i<s,let w:=beforeB (Bp+Int.ofNat i);token w=true∧first w=decide (i=0)∧last w=decide (i+1=s)) :
    (∀ z j,readA (afterA z) j=(output.data j z,decide (z=output.head j))) ∧
    (∀ i<2^s,let w:=afterB (D0+Int.ofNat i);masterLow w=decide (i=0)∧masterHigh w=decide (i+1=2^s)) ∧
    (∀ i,0<i → i≤s → let w:=afterB (D0-Int.ofNat i);token w=true∧first w=decide (i=s)∧last w=decide (i=1)) ∧
    (s=0 → token (afterB (D0-1))=false) :=by
  have allA:=texActualRootClosedPermanentMaterial source (2^s) cursor input output reports actual
    (fun j z=>readA (beforeA z) j) (fun j z=>readA (afterA z) j) (fun j z=>initial z j) copied exterior
  have allMaster : ∀ i<2^s,let w:=afterB (D0+Int.ofNat i);masterLow w=decide (i=0)∧masterHigh w=decide (i+1=2^s):=by
    intro i hi
    rw [heldB,home]
    exact master i hi
  exact ⟨fun z j=>allA j z,allMaster,texActualRootHeaderAtClosingHomeMaterial token first last beforeB afterB Bp D0 s home heldB header,by intro bad; omega⟩

end TwoTapes.Physical.Preparation
