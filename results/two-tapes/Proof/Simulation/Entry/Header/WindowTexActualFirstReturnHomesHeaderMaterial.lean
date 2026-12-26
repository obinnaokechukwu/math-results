module
public import WindowTexOriginalWritebackActualBothHomes
public import WindowTexActualFirstReturnChildRecordInletMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual real post-writeback guide return A1,Bp, followed by
the actual positive original parent header to Dp. This realizes
the authenticated first-lane comparator input pose A1,Dp, not an
assumed historical first-post table. Six fixed states. -/
def texActualFirstReturnHomesHeaderBankMaterial {a b : Nat}
    (lowA : Fin a→Bool) (bp token last : Fin b→Bool) : Table ((2+2)+2) a b :=
  phaseSpliceTable
    (phaseSpliceTable (texOriginalWritebackParkedALeftTable lowA) (texOriginalWritebackParkedBLeftTable bp) 1 0)
    (texActualFirstReturnChildRecordInletTableMaterial token last) (phaseSpliceNewMode 2 (1:Fin 2)) 0

theorem texActualFirstReturnHomesHeaderMeasuredMaterial {a b : Nat}
    (lowA : Fin a→Bool) (bp token last : Fin b→Bool)
    (c : Configuration 2 a b) (entry : c.state=0)
    (A1 Bp maxA maxB : Int)
    (aRange : A1≤c.headA ∧ c.headA≤maxA) (bRange : Bp≤c.headB ∧ c.headB≤maxB)
    (aGuide : ∀ z,A1≤z→z≤maxA→lowA (c.tapeA z)=decide (z=A1))
    (bGuide : ∀ z,Bp≤z→z≤maxB→bp (c.tapeB z)=decide (z=Bp))
    (s : Nat) (positive : 0<s)
    (header : ∀ i<s,token (c.tapeB (Bp+Int.ofNat i))=true ∧ last (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (ownsA ownsB : Int→Prop)
    (aLease : ∀ z,A1≤z→z≤maxA → ownsA z) (bLease : ∀ z,Bp≤z→z≤maxB → ownsB z)
    (headerLease : ∀ i≤s,ownsB (Bp+Int.ofNat i)) :
    let paid:=(((c.headA-A1).toNat+1)+((c.headB-Bp).toNat+1))+s
    ReadOnlyBankRun (texActualFirstReturnHomesHeaderBankMaterial lowA bp token last)
      (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)) paid
      (phaseSpliceNewMode (2+2) 1) A1 (Bp+Int.ofNat s) ownsA ownsB := by
  intro paid
  let home:=phaseSpliceTable (texOriginalWritebackParkedALeftTable lowA) (texOriginalWritebackParkedBLeftTable bp) 1 0
  let homePaid:=((c.headA-A1).toNat+1)+((c.headB-Bp).toNat+1)
  let seed:=phaseSpliceOldCfg 2 c
  have first:=texOriginalWritebackActualBothHomes lowA bp c entry A1 Bp maxA maxB aRange bRange aGuide bGuide ownsA ownsB aLease bLease
  let inlet : Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,A1,Bp⟩
  have second:=texActualFirstReturnChildRecordInletMeasuredMaterial token last inlet rfl s header
    (fun zero=>False.elim ((Nat.ne_of_gt positive) zero)) ownsA ownsB
    (aLease _ le_rfl (aRange.1.trans aRange.2)) headerLease
  have secondRun : ReadOnlyBankRun (texActualFirstReturnChildRecordInletTableMaterial token last) inlet s 1
      A1 (Bp+Int.ofNat s) ownsA ownsB := by
    simpa only [ite_eq_right (Nat.ne_of_gt positive)] using second
  exact readOnlyBankAppend home (texActualFirstReturnChildRecordInletTableMaterial token last) seed homePaid s
    (phaseSpliceNewMode 2 1) 0 1 A1 Bp A1 (Bp+Int.ofNat s) ownsA ownsB first secondRun positive

end TwoTapes.Physical.Preparation
