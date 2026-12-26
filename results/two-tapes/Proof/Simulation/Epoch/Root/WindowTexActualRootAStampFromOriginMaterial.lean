module
public import WindowTexActualRootAStationaryWriterMaterial
public import WindowTexActualRootLeftMeterFoldMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Pay the actual stationary author at absolute A origin,
then return to −3N with the genuine retained B master. -/
theorem texActualRootAStampFromOriginMaterial {a b : Nat}
    (low high : Fin b→Bool) (put : Fin a→Fin a) (c : Configuration 2 a b)
    (N : Nat) (positive : 0<N) (entry : c.state=0) (origin : c.headA=0)
    (chart : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i);low w=decide (i=0) ∧ high w=decide (i+1=N))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z ∧ writesA z)
    (grantB : ∀ i<N,ownsB (c.headB+Int.ofNat i)) :
    let U:=texActualRootAStationaryWriterTableMaterial (b:=b) put
    let F:=texActualRootLeftMeterFoldBankMaterial (a:=a) low high [false,true]
    let T:=phaseSpliceTable U F.table 1 (0:Fin 10)
    let seed:=phaseSpliceOldCfg F.count c
    let paid:=1+4*N
    let out:=run T seed paid
    TexEpochMeasuredBankCut T seed paid (phaseSpliceNewMode 2 F.stop) ownsA ownsB ∧
    out.headA=(-3:Int)*Int.ofNat N ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    out.tapeA=overwrite c.tapeA 0 (put (c.tapeA 0)) :=by
  intro U F T seed paid out
  have ng : 0≤Int.ofNat N:=Int.natCast_nonneg N
  have atA : ownsA c.headA ∧ writesA c.headA:=by
    rw [origin]
    exact grantA _ (by omega) (by omega)
  have atB : ownsB c.headB:=by
    have h:=grantB 0 positive
    change ownsB (c.headB+0) at h
    simpa only [Int.add_zero] using h
  obtain ⟨first,xA,xB,xHeldB,xWritten,_⟩:=texActualRootAStationaryWriterMaterial put c entry ownsA ownsB writesA atA.1 atB atA.2
  let x:=run U c 1
  let d:=phaseSpliceView (0:Fin 2) x
  have dA : d.headA=0:=xA.trans origin
  have dB : d.headB=c.headB:=xB
  have dHeldB : d.tapeB=c.tapeB:=xHeldB
  have dWritten : d.tapeA=overwrite c.tapeA 0 (put (c.tapeA 0)):=by
    have eq : d.tapeA=overwrite c.tapeA c.headA (put (c.tapeA c.headA)):=xWritten
    rw [origin] at eq
    exact eq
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
  obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend U F.table c 1 (4*N) 1 (0:Fin 10) F.stop
    ownsA ownsB first secondCut (Nat.mul_pos (by decide) positive)
  have final : out=phaseSpliceNewCfg 2 (run F.table (phaseSpliceView (0:Fin 10) x) (4*N)):=last
  refine ⟨cut,?_,(congrArg (fun q=>q.headB) final).trans (yB.trans dB),
    (congrArg (fun q=>q.tapeB) final).trans (yHeldB.trans dHeldB),
    (congrArg (fun q=>q.tapeA) final).trans (yHeldA.trans dWritten)⟩
  rw [final]
  change (run F.table (phaseSpliceView (0:Fin 10) x) (4*N)).headA=_
  have eq : (run F.table (phaseSpliceView (0:Fin 10) x) (4*N)).headA=
    d.headA-Int.ofNat (texActualRootLeftMeterSpanMaterial N [false,true]):=yA
  rw [eq,dA,span,show Int.ofNat (3*N)=3*Int.ofNat N from Int.natCast_mul _ _]
  omega

end TwoTapes.Physical.Preparation
