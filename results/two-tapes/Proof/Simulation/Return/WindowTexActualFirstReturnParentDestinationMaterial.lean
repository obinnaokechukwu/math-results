module
public import WindowTexActualFirstReturnParentHeaderMaterial
public import WindowTexActualFirstReturnHalfRecordHomeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual returned parent-side positioning. The unused short
stroke rows of the original mark-seek table are never executed:
the first seek handoff immediately enters the fresh staged odd
record parity scan. No stale short A field is inspected. -/
def texActualFirstReturnParentDestinationTableMaterial {a b : Nat}
    (bp token last marked : Fin b→Bool) (edge : Fin a→Fin 2) (low : Fin a→Bool) :
    Table (((3+2)+2)+6+(3+2)) a b :=
  phaseSpliceTable
    (phaseSpliceTable (texActualFirstReturnParentHeaderTableMaterial bp token last)
      (texActualRestoredMarkSourceTable marked (fun _=>false) (fun _=>false))
      (phaseSpliceNewMode (3+2) 1) 5)
    (texActualFirstReturnHalfRecordHomeTableMaterial edge low)
    (phaseSpliceNewMode ((3+2)+2) 0) (phaseSpliceOldMode 2 0)

theorem texActualFirstReturnParentDestinationMeasuredMaterial {a b : Nat}
    (bp token last marked : Fin b→Bool) (edge : Fin a→Fin 2) (low : Fin a→Bool)
    (c : Configuration 3 a b) (entry : c.state=0)
    (Bp : Int) (s center d : Nat) (positive : 0<s) (left : Bp≤c.headB-2)
    (headerRoom : Bp+Int.ofNat s≤c.headB) (radius : d≤center)
    (guide : ∀ z,Bp≤z→z≤c.headB-2→bp (c.tapeB z)=decide (z=Bp))
    (header : ∀ i<s,token (c.tapeB (Bp+Int.ofNat i))=true ∧
      last (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (markChart : ∀ i≤center,marked (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))=decide (i=center))
    (edgeChart : ∀ i≤2*d,edge (c.tapeA (c.headA+Int.ofNat i))=(if i=2*d then 1 else 0))
    (lowChart : ∀ i≤2*d,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int→Prop) (parkA : ownsA c.headA)
    (leaseHeader : ∀ z,Bp≤z→z≤c.headB → ownsB z)
    (leaseA : ∀ i≤2*d,ownsA (c.headA+Int.ofNat i))
    (leaseRecord : ∀ i≤center,ownsB (Bp+Int.ofNat s+Int.ofNat i)) :
    let seekPaid:=(c.headB-2-Bp).toNat+1
    let paid:=((2+seekPaid+s)+(center+1))+((2*d+1)+(2*d+1))
    ReadOnlyBankRun (texActualFirstReturnParentDestinationTableMaterial bp token last marked edge low)
      (phaseSpliceOldCfg (3+2) (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))))
      paid (phaseSpliceNewMode (((3+2)+2)+6) (phaseSpliceNewMode 3 1))
      c.headA (Bp+Int.ofNat s+Int.ofNat center-Int.ofNat d) ownsA ownsB := by
  intro seekPaid paid
  let headerBank:=texActualFirstReturnParentHeaderTableMaterial (a:=a) bp token last
  let markBank:=texActualRestoredMarkSourceTable marked (fun _ : Fin a=>false) (fun _ : Fin a=>false)
  let halfBank:=texActualFirstReturnHalfRecordHomeTableMaterial (b:=b) edge low
  let afterHeader : Configuration 6 a b:=⟨5,c.tapeA,c.tapeB,c.headA,Bp+Int.ofNat s⟩
  let afterMark : Configuration 3 a b:=⟨0,c.tapeA,c.tapeB,c.headA,Bp+Int.ofNat s+Int.ofNat center⟩
  have measuredHeader :=texActualFirstReturnParentHeaderMeasuredMaterial bp token last c entry Bp s positive left headerRoom guide header
    ownsA ownsB parkA leaseHeader
  have measuredMark:=texActualFirstReturnParentMarkSeekMaterial marked (fun _=>false) (fun _=>false)
    afterHeader center rfl markChart ownsA ownsB parkA leaseRecord
  let pre:=phaseSpliceTable headerBank markBank (phaseSpliceNewMode (3+2) 1) 5
  have first : ReadOnlyBankRun pre (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
      ((2+seekPaid+s)+(center+1)) (phaseSpliceNewMode ((3+2)+2) 0)
      c.headA (Bp+Int.ofNat s+Int.ofNat center) ownsA ownsB :=
    readOnlyBankAppend headerBank markBank (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
      (2+seekPaid+s) (center+1) (phaseSpliceNewMode (3+2) 1) 5 0
      c.headA (Bp+Int.ofNat s) c.headA (Bp+Int.ofNat s+Int.ofNat center) ownsA ownsB
      measuredHeader measuredMark (by omega)
  have halfLease (i : Nat) (hi : i≤d) : ownsB (afterMark.headB-Int.ofNat i) := by
    have cap : i≤center := hi.trans radius
    have eq : afterMark.headB-Int.ofNat i=Bp+Int.ofNat s+Int.ofNat (center-i) := by
      change Bp+Int.ofNat s+Int.ofNat center-Int.ofNat i=_
      simp only [Int.ofNat_eq_natCast]
      rw [Int.natCast_sub cap]
      omega
    rw [eq]
    exact leaseRecord _ (Nat.sub_le _ _)
  have measuredHalf :=texActualFirstReturnHalfRecordHomeMeasuredMaterial edge low afterMark rfl d edgeChart lowChart
    ownsA ownsB leaseA halfLease
  exact readOnlyBankAppend pre halfBank (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    ((2+seekPaid+s)+(center+1)) ((2*d+1)+(2*d+1)) (phaseSpliceNewMode ((3+2)+2) 0)
    (phaseSpliceOldMode 2 0) (phaseSpliceNewMode 3 1)
    c.headA (Bp+Int.ofNat s+Int.ofNat center) c.headA (Bp+Int.ofNat s+Int.ofNat center-Int.ofNat d)
    ownsA ownsB first measuredHalf (by omega)

end TwoTapes.Physical.Preparation
