module
public import WindowTexActualFirstReturnTwoLeftMaterial
public import WindowTexOriginalActualRetainedParkedBReverse
public import WindowTexActualFirstReturnChildRecordInletMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- From the actual returned child header origin Bc, both tapes
echo through two left ticks, the unique authored Bp guide, and
the original positive parent header. This does not assume any
mark on the returned child body. -/
def texActualFirstReturnParentHeaderTableMaterial {a b : Nat}
    (bp token last : Fin b→Bool) : Table ((3+2)+2) a b :=
  phaseSpliceTable
    (phaseSpliceTable texActualFirstReturnTwoLeftTableMaterial
      (taggedSeekTable .b .reverse (fun _ : Fin a=>false) bp) 2 0)
    (texActualFirstReturnChildRecordInletTableMaterial token last) (phaseSpliceNewMode 3 1) 0

theorem texActualFirstReturnParentHeaderMeasuredMaterial {a b : Nat}
    (bp token last : Fin b→Bool) (c : Configuration 3 a b) (entry : c.state=0)
    (Bp : Int) (s : Nat) (positive : 0<s)
    (left : Bp≤c.headB-2) (headerRoom : Bp+Int.ofNat s≤c.headB)
    (guide : ∀ z,Bp≤z→z≤c.headB-2→bp (c.tapeB z)=decide (z=Bp))
    (header : ∀ i<s,token (c.tapeB (Bp+Int.ofNat i))=true ∧
      last (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ z,Bp≤z→z≤c.headB → ownsB z) :
    let seekPaid:=(c.headB-2-Bp).toNat+1
    ReadOnlyBankRun (texActualFirstReturnParentHeaderTableMaterial bp token last)
      (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)) (2+seekPaid+s)
      (phaseSpliceNewMode (3+2) 1) c.headA (Bp+Int.ofNat s) ownsA ownsB := by
  intro seekPaid
  simp only [Int.ofNat_eq_natCast] at headerRoom
  let seek:=taggedSeekTable .b .reverse (fun _ : Fin a=>false) bp
  let hbank:=texActualFirstReturnChildRecordInletTableMaterial (a:=a) token last
  let mid : Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB-2⟩
  let inlet : Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,c.headA,Bp⟩
  have leftRun :=texActualFirstReturnTwoLeftMeasuredMaterial c entry ownsA ownsB park
    (fun i hi=>lease _ (by simp only [Int.ofNat_eq_natCast]; omega) (by simp only [Int.ofNat_eq_natCast]; omega))
  have seekRun : ReadOnlyBankRun seek mid seekPaid 1 c.headA Bp ownsA ownsB :=
    texOriginalActualRetainedParkedBReverse bp mid rfl Bp left guide
      ownsA ownsB park (fun z lo hi=>lease z lo (by change z≤c.headB-2 at hi; omega))
  let pre:=phaseSpliceTable texActualFirstReturnTwoLeftTableMaterial seek 2 0
  have first : ReadOnlyBankRun pre (phaseSpliceOldCfg 2 c) (2+seekPaid)
      (phaseSpliceNewMode 3 1) c.headA Bp ownsA ownsB :=
    readOnlyBankAppend texActualFirstReturnTwoLeftTableMaterial seek c 2 seekPaid 2 0 1
      c.headA (c.headB-2) c.headA Bp ownsA ownsB leftRun seekRun (by dsimp [seekPaid]; omega)
  have hrun:=texActualFirstReturnChildRecordInletMeasuredMaterial token last inlet rfl s header
    (fun zero=>False.elim ((Nat.ne_of_gt positive) zero)) ownsA ownsB park
    (fun i hi=>lease _ (by change Bp≤Bp+Int.ofNat i; simp only [Int.ofNat_eq_natCast]; omega) (by change Bp+Int.ofNat i≤c.headB; simp only [Int.ofNat_eq_natCast]; omega))
  have lastRun : ReadOnlyBankRun hbank inlet s 1 c.headA (Bp+Int.ofNat s) ownsA ownsB := by
    simpa only [ite_eq_right (Nat.ne_of_gt positive)] using hrun
  exact readOnlyBankAppend pre hbank (phaseSpliceOldCfg 2 c) (2+seekPaid) s
    (phaseSpliceNewMode 3 1) 0 1 c.headA Bp c.headA (Bp+Int.ofNat s)
    ownsA ownsB first lastRun positive

end TwoTapes.Physical.Preparation
