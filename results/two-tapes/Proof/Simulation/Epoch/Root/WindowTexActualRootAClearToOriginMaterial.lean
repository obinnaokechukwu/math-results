module
public import WindowTexActualRootAInclusiveGuideClearMaterial
public import WindowTexActualRootLeftMeterFoldMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Inclusive write over the bounded A corridor followed by
a true master-metered return from +3N to absolute origin.
This is a real additional scratch preparation, not an
inferred origin from the currently moving virtual mark. -/
theorem texActualRootAClearToOriginMaterial {a b : Nat}
    (low high : Fin b→Bool) (put : Fin a→Fin a) (c : Configuration 2 a b)
    (N : Nat) (positive : 0<N) (entry : c.state=0) (leftPose : c.headA=(-3:Int)*Int.ofNat N)
    (chart : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i);low w=decide (i=0) ∧ high w=decide (i+1=N))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z ∧ writesA z)
    (grantB : ∀ i<N,ownsB (c.headB+Int.ofNat i)) :
    let H:=texActualRootAWriteFoldBankMaterial low high put 3
    let V:=phaseSpliceTable H.table (texActualRootAStationaryWriterTableMaterial (b:=b) put) H.stop 0
    let F:=texActualRootLeftMeterFoldBankMaterial (a:=a) low high [false,true]
    let T:=phaseSpliceTable V F.table (phaseSpliceNewMode H.count 1) (0:Fin 10)
    let c0:=phaseSpliceOldCfg 2 (H.enter c)
    let seed:=phaseSpliceOldCfg F.count c0
    let paid:=(6*N+1)+4*N
    let out:=run T seed paid
    TexEpochMeasuredBankCut T seed paid (phaseSpliceNewMode (H.count+2) F.stop) ownsA ownsB ∧
    out.headA=0 ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    out.tapeA=texActualRootAWritePrefixMaterial put c.tapeA c.headA (6*N+1) ∧ paid=10*N+1 :=by
  intro H V F T c0 seed paid out
  have ng : 0≤Int.ofNat N:=Int.natCast_nonneg N
  have scanGrant (i : Nat) (hi : i≤6*N) : ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i):=by
    have cap : Int.ofNat i≤Int.ofNat (6*N):=Int.ofNat_le.mpr hi
    rw [show Int.ofNat (6*N)=6*Int.ofNat N from Int.natCast_mul _ _] at cap
    have zero : 0≤Int.ofNat i:=Int.natCast_nonneg i
    rw [leftPose]
    exact grantA _ (by omega) (by omega)
  obtain ⟨first,xA,xB,xHeldB,xWritten⟩:=texActualRootAInclusiveGuideClearMaterial low high put c N positive entry chart ownsA ownsB writesA scanGrant grantB
  let x:=run V c0 (6*N+1)
  let d:=phaseSpliceView (0:Fin 2) x
  have dA : d.headA=3*Int.ofNat N:=by
    change d.headA=c.headA+Int.ofNat (6*N) at xA
    rw [xA,leftPose,show Int.ofNat (6*N)=6*Int.ofNat N from Int.natCast_mul _ _]
    omega
  have dB : d.headB=c.headB:=xB
  have dHeldB : d.tapeB=c.tapeB:=xHeldB
  have dWritten : d.tapeA=texActualRootAWritePrefixMaterial put c.tapeA c.headA (6*N+1):=xWritten
  have span : texActualRootLeftMeterSpanMaterial N [false,true]=3*N:=by
    change 0+N+(N+N)=3*N
    omega
  have clock : texActualRootLeftMeterPaidMaterial N [false,true]=4*N:=by
    change 0+(N+N)+(N+N)=4*N
    omega
  have retGrant (i : Nat) (hi : i≤texActualRootLeftMeterSpanMaterial N [false,true]) : ownsA (d.headA-Int.ofNat i):=by
    rw [span] at hi
    have cap : Int.ofNat i≤Int.ofNat (3*N):=Int.ofNat_le.mpr hi
    rw [show Int.ofNat (3*N)=3*Int.ofNat N from Int.natCast_mul _ _] at cap
    have zero : 0≤Int.ofNat i:=Int.natCast_nonneg i
    rw [dA]
    exact (grantA _ (by omega) (by omega)).1
  have dChart (i : Nat) (hi : i<N) : let w:=d.tapeB (d.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N):=by
    rw [dB,dHeldB]
    exact chart i hi
  obtain ⟨second,yA,yB,yHeldA,yHeldB⟩:=texActualRootLeftMeterFoldMaterial low high d N positive rfl [false,true]
    dChart ownsA ownsB retGrant (fun i hi=>by rw [dB]; exact grantB i hi)
  rw [clock] at second yA yB yHeldA yHeldB
  have secondCut : TexEpochMeasuredBankCut F.table (phaseSpliceView (0:Fin 10) x) (4*N) F.stop ownsA ownsB:=second
  obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend V F.table c0 (6*N+1) (4*N) (phaseSpliceNewMode H.count 1) (0:Fin 10) F.stop
    ownsA ownsB first secondCut (Nat.mul_pos (by decide) positive)
  have final : out=phaseSpliceNewCfg (H.count+2) (run F.table (phaseSpliceView (0:Fin 10) x) (4*N)):=last
  refine ⟨cut,?_,(congrArg (fun q=>q.headB) final).trans (yB.trans dB),
    (congrArg (fun q=>q.tapeB) final).trans (yHeldB.trans dHeldB),
    (congrArg (fun q=>q.tapeA) final).trans (yHeldA.trans dWritten),?_⟩
  · rw [final]
    change (run F.table (phaseSpliceView (0:Fin 10) x) (4*N)).headA=_
    have eq : (run F.table (phaseSpliceView (0:Fin 10) x) (4*N)).headA=
      d.headA-Int.ofNat (texActualRootLeftMeterSpanMaterial N [false,true]):=yA
    rw [eq,dA,span,show Int.ofNat (3*N)=3*Int.ofNat N from Int.natCast_mul _ _]
    omega
  · change (6*N+1)+4*N=10*N+1
    omega

end TwoTapes.Physical.Preparation
