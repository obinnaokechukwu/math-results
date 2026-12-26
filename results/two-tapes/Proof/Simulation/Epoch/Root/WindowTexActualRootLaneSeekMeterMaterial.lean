module
public import WindowTexActualRootPermanentMarkSeekMaterial
public import WindowTexActualRootBDirectionalSweepMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Six literal states. First seek the actual permanent track
mark, then use the retained physical master for a radius
2N to its left. Actual B is returned to its original D0.
Both tapes are unchanged at the attained endpoint. -/
def texActualRootLaneSeekMeterTableMaterial {a b : Nat}
    (mark : Fin a → Bool) (low high : Fin b → Bool) : Table 6 a b :=
  phaseSpliceTable (signedRulerDriveTable (b:=b) mark .right .stay false)
    (texActualRootRadiusMeterTableMaterial (a:=a) low high) 1 0

theorem texActualRootLaneSeekMeterMaterial {a b : Nat}
    (mark : Fin a → Bool) (low high : Fin b → Bool)
    (c : Configuration 2 a b) (entry : c.state=0)
    (N : Nat) (positive : 0<N) (center : Int)
    (centerLow : -Int.ofNat (N-1)≤center) (centerHigh : center≤Int.ofNat (N-1))
    (left : (-3:Int)*Int.ofNat N≤c.headA) (before : c.headA≤center)
    (chartA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → mark (c.tapeA z)=decide (z=center))
    (chartB : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N))
    (ownsA ownsB : Int → Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z)
    (grantB : ∀ i<N,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualRootLaneSeekMeterTableMaterial mark low high
    let seed:=phaseSpliceOldCfg 4 c
    let startPaid:=(center-c.headA).toNat+1
    let paid:=startPaid+(N+N)
    let out:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 5 ownsA ownsB ∧
    out.headA=center-2*Int.ofNat N ∧ out.headB=c.headB ∧
    out.tapeA=c.tapeA ∧ out.tapeB=c.tapeB ∧ paid≤8*N+1 :=by
  intro T seed startPaid paid out
  let U:=signedRulerDriveTable (b:=b) mark .right .stay false
  let V:=texActualRootRadiusMeterTableMaterial (a:=a) low high
  let x:=run U c startPaid
  let d:=phaseSpliceView (0:Fin 2) x
  have grow : Int.ofNat (N-1)≤Int.ofNat N:=Int.ofNat_le.mpr (Nat.sub_le N 1)
  have nonneg : 0≤Int.ofNat N:=Int.natCast_nonneg N
  have right : center≤3*Int.ofNat N:=by omega
  have park : ownsB c.headB:=by
    have h:=grantB 0 positive
    change ownsB (c.headB+0) at h
    simpa only [Int.add_zero] using h
  obtain ⟨first,xA,xB,xHeld,pbound⟩:=texActualRootPermanentMarkSeekMaterial mark c entry N center left before right chartA ownsA ownsB grantA park
  have dxA : d.headA=center:=xA
  have dxB : d.headB=c.headB:=xB
  have dxHeld : d.tapeA=c.tapeA ∧ d.tapeB=c.tapeB:=xHeld startPaid (Nat.le_refl _)
  have dc : ∀ i<N,let w:=d.tapeB (d.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N):=by
    intro i hi
    rw [dxB,dxHeld.2]
    exact chartB i hi
  have da (i : Nat) (hi : i≤N+N) : ownsA (d.headA-Int.ofNat i) :=by
    rw [dxA]
    have ic : Int.ofNat i≤Int.ofNat (N+N):=Int.ofNat_le.mpr hi
    rw [show Int.ofNat (N+N)=Int.ofNat N+Int.ofNat N from Int.natCast_add _ _] at ic
    have iz : 0≤Int.ofNat i:=Int.natCast_nonneg i
    exact grantA _ (by omega) (by omega)
  obtain ⟨second,yA,yB,yPosA,yPosB⟩:=texActualRootRadiusMeterMeasuredMaterial low high d N positive rfl dc
    ownsA ownsB (fun i hi=>by rw [dxB]; exact grantB i hi) da
  have secondCut : TexEpochMeasuredBankCut V (phaseSpliceView (0:Fin 4) x) (N+N) 3 ownsA ownsB:=second
  obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend U V c startPaid (N+N) 1 0 3 ownsA ownsB first secondCut (by omega)
  have final : out=phaseSpliceNewCfg 2 (run V (phaseSpliceOldCfg 2 d) (N+N)):=last
  have finalA : out.headA=center-2*Int.ofNat N:=by
    rw [final]
    change (run V (phaseSpliceOldCfg 2 d) (N+N)).headA=_
    rw [yPosA,dxA,show Int.ofNat (N+N)=Int.ofNat N+Int.ofNat N from Int.natCast_add _ _]
    omega
  have finalB : out.headB=c.headB:=(congrArg (fun y=>y.headB) final).trans (yPosB.trans dxB)
  refine ⟨cut,finalA,finalB,(congrArg (fun y=>y.tapeA) final).trans (yA.trans dxHeld.1),
    (congrArg (fun y=>y.tapeB) final).trans (yB.trans dxHeld.2),?_⟩
  change startPaid+(N+N)≤8*N+1
  have pp : startPaid≤6*N+1:=pbound
  omega

end TwoTapes.Physical.Preparation
