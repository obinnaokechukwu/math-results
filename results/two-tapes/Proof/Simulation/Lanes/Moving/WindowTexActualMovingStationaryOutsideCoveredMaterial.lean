module
public import WindowTexActualMovingRetiredPayloadCausalMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The union of actual retired emission positions and the current
remaining signed W window. This is a logical coordinate set of the
one measured moving path, not an extra physical record. -/
def TexActualMovingCoveredCoordinateMaterial {k:Nat}
    (origin:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat)
    (n m:Nat) (l:Fin k) (z:Int):Prop:=
  ∃ i≤n*used l+6*m,z=texActualSignedWindowColumnMaterial origin reverse m i l

theorem texActualMovingCoveredMonotoneMaterial {k:Nat}
    (origin:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat)
    (n m advance:Nat) (l:Fin k) (z:Int)
    (covered:TexActualMovingCoveredCoordinateMaterial origin reverse used n m l z):
    TexActualMovingCoveredCoordinateMaterial origin reverse used (n+advance) m l z:=by
  obtain ⟨i,cap,eq⟩:=covered
  have mul:n*used l≤(n+advance)*used l:=Nat.mul_le_mul_right _ (by omega)
  exact ⟨i,by omega,eq⟩

/-- The actual moving child starts in the predicted m radius and
moves at most m. Its full logical head envelope is contained in
the true currently addressed W record, for either orientation. -/
theorem texActualMovingCurrentWindowContainsEnvelopeMaterial {k:Nat}
    (origin:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat)
    (n m:Nat) (l:Fin k) (z:Int)
    (inside:let center:=texActualMovingCenterAtMaterial origin reverse used n
      center l-Int.ofNat (2*m)≤z ∧ z≤center l+Int.ofNat (2*m)):
    TexActualMovingCoveredCoordinateMaterial origin reverse used n m l z :=by
  let center:=texActualMovingCenterAtMaterial origin reverse used n
  have range:center l-Int.ofNat (2*m)≤z ∧ z≤center l+Int.ofNat (2*m):=inside
  clear inside
  let off:=if reverse l then center l+Int.ofNat (3*m)-z else z-center l+Int.ofNat (3*m)
  have nonneg:0≤off:=by
    unfold off
    split <;> simp only [Int.ofNat_eq_natCast,Int.natCast_mul] at range ⊢ <;> omega
  let i:=off.toNat
  have cast:Int.ofNat i=off:=Int.toNat_of_nonneg nonneg
  have bound:Int.ofNat i≤Int.ofNat (6*m):=by
    rw [cast]
    unfold off
    split <;> simp only [Int.ofNat_eq_natCast,Int.natCast_mul] at range ⊢ <;> omega
  have iCap:i≤6*m:=Int.ofNat_le.mp bound
  have value:z=texActualSignedWindowColumnMaterial center reverse m i l:=by
    unfold texActualSignedWindowColumnMaterial
    have cast':(i:Int)=off:=cast
    rw [cast']
    cases turn:reverse l <;> simp only [off,turn,Bool.false_eq_true,ite_false,ite_true,Int.ofNat_eq_natCast] <;> omega
  have coordinate:=texActualMovingCenterAtColumnMaterial origin reverse used n m i l
  exact ⟨n*used l+i,by omega,value.trans coordinate⟩

/-- Outside the already-covered emission/current window, actual
stationary data and marks equal the live logical record. The
stationary tape is NOT asserted to hold the moving window updates
until real writeback. -/
def TexActualMovingStationaryOutsideCoveredMaterial {k g B:Nat}
    (read:Fin B→Fin k→Fin g×Bool) (D0:Int) (L m n:Nat)
    (parent:TexActualVirtualRecordMaterial k g)
    (origin:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat)
    (v:TexActualVirtualRecordMaterial k g) (tape:Int→Fin B):Prop:=
  ∀ i≤4*L,∀ l:Fin k,
    let z:=texActualFixedRecordCoordinate parent L i l
    ¬TexActualMovingCoveredCoordinateMaterial origin reverse used n m l z→
    read (tape (D0+Int.ofNat i)) l=(v.data l z,decide (z=v.head l))

/-- The exact measured moving phase preserves actual station words
until the real writeback, and its same chosen strict child's virtual
run can only touch covered coordinates. Carry the outside-station
chart on either a successful shift (advance=1) or the last/failed
case before genuine writeback (advance=0). -/
theorem texActualMovingStationaryOutsideCoveredCarryMaterial {k g B:Nat}
    (read:Fin B→Fin k→Fin g×Bool) (D0:Int) (L m n advance:Nat)
    (parent entry out:TexActualVirtualRecordMaterial k g)
    (origin:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor:Nat) (rows:List (Fin k→Fin g))
    (actual:texActualVirtualRun source m cursor entry=some (out,rows))
    (before after:Int→Fin B)
    (prior:TexActualMovingStationaryOutsideCoveredMaterial read D0 L m n parent origin reverse used entry before)
    (fit:∀ l,let center:=texActualMovingCenterAtMaterial origin reverse used n
      center l-Int.ofNat m≤entry.head l ∧ entry.head l≤center l+Int.ofNat m)
    (held:∀ i≤4*L,∀ l,read (after (D0+Int.ofNat i)) l=read (before (D0+Int.ofNat i)) l):
    TexActualMovingStationaryOutsideCoveredMaterial read D0 L m (n+advance) parent origin reverse used out after :=by
  intro i hi l z outside
  rw [held i hi l]
  have oldOutside:¬TexActualMovingCoveredCoordinateMaterial origin reverse used n m l z:=by
    intro old
    exact outside (texActualMovingCoveredMonotoneMaterial origin reverse used n m advance l z old)
  have word:=prior i hi l oldOutside
  have range:entry.head l-Int.ofNat m≤out.head l ∧ out.head l≤entry.head l+Int.ofNat m:=
    (texActualVirtualRunLengthAndHeadEnvelope source m cursor entry out rows actual).2 l
  have fitL:=fit l
  let center:=texActualMovingCenterAtMaterial origin reverse used n
  have headRange:center l-Int.ofNat m≤entry.head l ∧ entry.head l≤center l+Int.ofNat m:=fitL
  have away:z<entry.head l-Int.ofNat m∨entry.head l+Int.ofNat m<z:=by
    by_contra! h
    have coveredRange:center l-Int.ofNat (2*m)≤z ∧ z≤center l+Int.ofNat (2*m):=by
      simp only [Int.ofNat_eq_natCast,Int.natCast_mul] at headRange h ⊢
      omega
    exact oldOutside (texActualMovingCurrentWindowContainsEnvelopeMaterial origin reverse used n m l z coveredRange)
  have data:=texActualVirtualRunOutsideHeadEnvelopeData source m cursor entry out rows actual l z away
  have neEntry:z≠entry.head l:=by rcases away with h|h <;> omega
  have neOut:z≠out.head l:=by rcases away with h|h <;> omega
  rw [word,data,decide_eq_false neEntry,decide_eq_false neOut]

end TwoTapes.Physical.Preparation
