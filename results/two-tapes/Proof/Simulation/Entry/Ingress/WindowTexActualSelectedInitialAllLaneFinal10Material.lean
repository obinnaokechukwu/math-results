module
public import WindowTexActualInitialLaneInvariantMaterial
public import WindowTexActualFirstMovingLaunch10Material
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual final10 after the genuine completed k-lane invariant. Real authored D-high and protected short/whole A chart supply literal measured read-only launch to A2,W+m on the same physical tape and exact charged clock. -/
theorem texActualSelectedInitialAllLaneFinal10Material {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (A1 Dp Bc B0 : Int) (K N m L : Nat) (q : Fin k→Nat) (kp : 0<k)
    (mp : 0<m) (scale : L=(N+2)*m) (Kroom : 8≤K)
    (beforeB : Int→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (x : Configuration (texActualR6OneLaneCountMaterial k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (inv : TexActualInitialLaneInvariantMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q beforeB k x)
    (ownsA ownsB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i))
    (parentB : ∀ z,Dp≤z → z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m) → ownsB z) :
    let dHigh:=fun w : Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>texEpochLaneGuideRead G hg w (Fin.last k)
    let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
    let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
    let nav:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let T:=texActualFirstMovingLaunch10TableMaterial dHigh lo hi nav
    let seed:=phaseSpliceView (0:Fin 10) x
    let paid:=(4*L+1)+(m+m)+(K*m+1)
    let out:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 9 ownsA ownsB ∧ paid≤(K+6)*L ∧
    out=⟨9,x.tapeA,x.tapeB,A1+Int.ofNat (K*m),Dp+Int.ofNat (4*L+1+m)⟩ := by
  intro dHigh lo hi nav T seed paid out
  let c:=phaseSpliceView (0:Fin 2) x
  have cA : c.headA=A1 := inv.headA
  have cB : c.headB=Dp := inv.headB
  have two : 2*m≤L := by rw [scale]; exact Nat.mul_le_mul_right m (by omega)
  have Kp : 0<K := by omega
  have wid : K*m<K*L := Nat.mul_lt_mul_of_pos_left (by omega) Kp
  have small : m≤K*m := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right m (show 1≤K by omega)
  have shortLease (i : Nat) (h : i<m) : ownsA (c.headA+Int.ofNat i) := by
    rw [cA]
    exact parentA i ((h.trans_le small).trans wid)
  have wholeLease (i : Nat) (h : i≤K*m) : ownsA (c.headA+Int.ofNat i) := by
    rw [cA]
    exact parentA i (h.trans_lt wid)
  have bLease (i : Nat) (h : i≤4*L+1+m) : ownsB (c.headB+Int.ofNat i) := by
    rw [cB]
    apply parentB
    · exact Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    · have le : i≤4*L+1+6*m := by omega
      have h' : Dp+Int.ofNat i≤Dp+Int.ofNat (4*L+1+6*m) := Int.add_le_add_left (Int.ofNat_le.mpr le) Dp
      simpa only [Int.natCast_add,Int.ofNat_eq_natCast,Int.add_assoc] using h'
  obtain ⟨cut,pose⟩:=texActualFirstMovingLaunch10MeasuredMaterial dHigh lo hi nav c rfl L m (K*m) mp (Nat.mul_pos Kp mp)
    (fun i h=>by rw [cB]; exact inv.stationHigh kp i h)
    (fun i h=>by rw [cA]; exact inv.short i h)
    (fun i h=>by rw [cA]; exact inv.firstHigh i h)
    ownsA ownsB shortLease wholeLease bLease
  have seedEq : seed=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 4 c) := rfl
  have clock : paid≤(K+6)*L := by
    have bound:=Nat.mul_le_mul_left K (show m≤L by omega)
    dsimp [paid]
    rw [Nat.add_mul]
    omega
  refine ⟨?_,clock,?_⟩
  · rw [seedEq]; exact cut
  · change run T seed paid=⟨9,x.tapeA,x.tapeB,A1+Int.ofNat (K*m),Dp+Int.ofNat (4*L+1+m)⟩
    rw [seedEq]
    have h : run T (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 4 c)) paid=
        ⟨9,c.tapeA,c.tapeB,c.headA+Int.ofNat (K*m),c.headB+Int.ofNat (4*L+1+m)⟩ := pose
    have sameA : c.tapeA=x.tapeA := rfl
    have sameB : c.tapeB=x.tapeB := rfl
    simpa only [cA,cB,sameA,sameB] using h

end TwoTapes.Physical.Preparation
