module
public import WindowTexActualRootLeftMeterFoldMaterial
public import WindowTexActualRootAInclusiveGuideClearMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texActualRootThreeRadiusSpanMaterial (N : Nat) :
    texActualRootLeftMeterSpanMaterial N [false,true]=3*N ∧
    texActualRootLeftMeterPaidMaterial N [false,true]=4*N ∧
    texActualRootLeftMeterSpanMaterial N [false,false,false]=6*N ∧
    texActualRootLeftMeterPaidMaterial N [false,false,false]=6*N :=by
  change (0+N+(N+N))=3*N ∧ (0+(N+N)+(N+N))=4*N ∧
    (0+(N+N)+(N+N)+(N+N))=6*N ∧ (0+(N+N)+(N+N)+(N+N))=6*N
  omega

/-- The physically executed inclusive root A clearing:
left 3N by the true master, write each coordinate from
−3N to +3N inclusive, then return left 6N via that same
retained master. No arbitrary fresh guide condition is assumed. -/
theorem texActualRootBoundedAClearMaterial {a b : Nat}
    (low high : Fin b→Bool) (put : Fin a→Fin a) (c : Configuration 2 a b)
    (N : Nat) (positive : 0<N) (entry : c.state=0) (origin : c.headA=0)
    (chart : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z ∧ writesA z)
    (grantB : ∀ i<N,ownsB (c.headB+Int.ofNat i)) :
    let F:=texActualRootLeftMeterFoldBankMaterial (a:=a) low high [false,true]
    let H:=texActualRootAWriteFoldBankMaterial low high put 3
    let V:=phaseSpliceTable H.table (texActualRootAStationaryWriterTableMaterial (b:=b) put) H.stop 0
    let Q:=phaseSpliceTable F.table V F.stop 0
    let J:=texActualRootLeftMeterFoldBankMaterial (a:=a) low high [false,false,false]
    let launch : Fin J.count:=(0:Fin 14)
    let T:=phaseSpliceTable Q J.table (phaseSpliceNewMode F.count (phaseSpliceNewMode H.count 1)) launch
    let c0:=phaseSpliceOldCfg (H.count+2) (F.enter c)
    let seed:=phaseSpliceOldCfg J.count c0
    let paid:=4*N+(6*N+1)+6*N
    let out:=run T seed paid
    TexEpochMeasuredBankCut T seed paid (phaseSpliceNewMode (F.count+(H.count+2)) J.stop) ownsA ownsB ∧
    out.headA=(-3:Int)*Int.ofNat N ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    out.tapeA=texActualRootAWritePrefixMaterial put c.tapeA ((-3:Int)*Int.ofNat N) (6*N+1) ∧
    paid=16*N+1 :=by
  intro F H V Q J launch T c0 seed paid out
  obtain ⟨span1,paid1,span3,paid3⟩:=texActualRootThreeRadiusSpanMaterial N
  have n0 : 0≤Int.ofNat N:=Int.natCast_nonneg N
  have leftGrant (i : Nat) (hi : i≤texActualRootLeftMeterSpanMaterial N [false,true]) :
      ownsA (c.headA-Int.ofNat i) :=by
    rw [span1] at hi
    have cap : Int.ofNat i≤Int.ofNat (3*N):=Int.ofNat_le.mpr hi
    rw [show Int.ofNat (3*N)=3*Int.ofNat N from Int.natCast_mul _ _] at cap
    have zero : 0≤Int.ofNat i:=Int.natCast_nonneg i
    rw [origin]
    exact (grantA _ (by omega) (by omega)).1
  obtain ⟨first,xA,xB,xHeldA,xHeldB⟩:=texActualRootLeftMeterFoldMaterial low high c N positive entry [false,true] chart ownsA ownsB leftGrant grantB
  rw [paid1] at first xA xB xHeldA xHeldB
  let x:=run F.table (F.enter c) (4*N)
  let d:=phaseSpliceView (0:Fin 2) x
  have dA : d.headA=(-3:Int)*Int.ofNat N:=by
    change d.headA=c.headA-Int.ofNat (texActualRootLeftMeterSpanMaterial N [false,true]) at xA
    rw [xA,origin,span1,show Int.ofNat (3*N)=3*Int.ofNat N from Int.natCast_mul _ _]
    omega
  have dB : d.headB=c.headB:=xB
  have dHeldA : d.tapeA=c.tapeA:=xHeldA
  have dHeldB : d.tapeB=c.tapeB:=xHeldB
  have dChart (i : Nat) (hi : i<N) : let w:=d.tapeB (d.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N):=by
    rw [dB,dHeldB]
    exact chart i hi
  have clearGrant (i : Nat) (hi : i≤6*N) : ownsA (d.headA+Int.ofNat i) ∧ writesA (d.headA+Int.ofNat i) :=by
    have cap : Int.ofNat i≤Int.ofNat (6*N):=Int.ofNat_le.mpr hi
    rw [show Int.ofNat (6*N)=6*Int.ofNat N from Int.natCast_mul _ _] at cap
    have zero : 0≤Int.ofNat i:=Int.natCast_nonneg i
    rw [dA]
    exact grantA _ (by omega) (by omega)
  obtain ⟨second,yA,yB,yHeldB,yWritten⟩:=texActualRootAInclusiveGuideClearMaterial low high put d N positive rfl dChart
    ownsA ownsB writesA clearGrant (fun i hi=>by rw [dB]; exact grantB i hi)
  have cut2 : TexEpochMeasuredBankCut V (phaseSpliceView (0:Fin (H.count+2)) x) (6*N+1)
      (phaseSpliceNewMode H.count 1) ownsA ownsB:=second
  obtain ⟨two,end2⟩:=texEpochMeasuredBankAppend F.table V (F.enter c) (4*N) (6*N+1) F.stop 0
    (phaseSpliceNewMode H.count 1) ownsA ownsB first cut2 (Nat.succ_pos _)
  let y:=run Q c0 (4*N+(6*N+1))
  let e:=phaseSpliceView (0:Fin 2) y
  have endY : y=phaseSpliceNewCfg F.count (run V (phaseSpliceView (0:Fin (H.count+2)) x) (6*N+1)):=end2
  have eA : e.headA=3*Int.ofNat N:=by
    change y.headA=_
    rw [endY]
    change (run V (phaseSpliceView (0:Fin (H.count+2)) x) (6*N+1)).headA=_
    rw [show (run V (phaseSpliceView (0:Fin (H.count+2)) x) (6*N+1)).headA=d.headA+Int.ofNat (6*N) from yA,
      dA,show Int.ofNat (6*N)=6*Int.ofNat N from Int.natCast_mul _ _]
    omega
  have eB : e.headB=c.headB:=(congrArg (fun q=>q.headB) endY).trans (yB.trans dB)
  have eHeldB : e.tapeB=c.tapeB:=(congrArg (fun q=>q.tapeB) endY).trans (yHeldB.trans dHeldB)
  have eWritten : e.tapeA=texActualRootAWritePrefixMaterial put c.tapeA ((-3:Int)*Int.ofNat N) (6*N+1):=by
    change y.tapeA=_
    rw [endY]
    change (run V (phaseSpliceView (0:Fin (H.count+2)) x) (6*N+1)).tapeA=_
    rw [show (run V (phaseSpliceView (0:Fin (H.count+2)) x) (6*N+1)).tapeA=
      texActualRootAWritePrefixMaterial put d.tapeA d.headA (6*N+1) from yWritten,dHeldA,dA]
  have rightGrant (i : Nat) (hi : i≤texActualRootLeftMeterSpanMaterial N [false,false,false]) :
      ownsA (e.headA-Int.ofNat i) :=by
    rw [span3] at hi
    have cap : Int.ofNat i≤Int.ofNat (6*N):=Int.ofNat_le.mpr hi
    rw [show Int.ofNat (6*N)=6*Int.ofNat N from Int.natCast_mul _ _] at cap
    have zero : 0≤Int.ofNat i:=Int.natCast_nonneg i
    rw [eA]
    exact (grantA _ (by omega) (by omega)).1
  have eChart (i : Nat) (hi : i<N) : let w:=e.tapeB (e.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N):=by
    rw [eB,eHeldB]
    exact chart i hi
  obtain ⟨third,zA,zB,zHeldA,zHeldB⟩:=texActualRootLeftMeterFoldMaterial low high e N positive rfl [false,false,false]
    eChart ownsA ownsB rightGrant (fun i hi=>by rw [eB]; exact grantB i hi)
  rw [paid3] at third zA zB zHeldA zHeldB
  have cut3 : TexEpochMeasuredBankCut J.table (phaseSpliceView launch y) (6*N) J.stop ownsA ownsB:=third
  have qp : 0<6*N:=Nat.mul_pos (by decide) positive
  obtain ⟨allCut,last⟩:=texEpochMeasuredBankAppend Q J.table c0 (4*N+(6*N+1)) (6*N)
    (phaseSpliceNewMode F.count (phaseSpliceNewMode H.count 1)) launch J.stop ownsA ownsB two cut3 qp
  have final : out=phaseSpliceNewCfg (F.count+(H.count+2)) (run J.table (phaseSpliceView launch y) (6*N)):=last
  refine ⟨allCut,?_,(congrArg (fun q=>q.headB) final).trans (zB.trans eB),
    (congrArg (fun q=>q.tapeB) final).trans (zHeldB.trans eHeldB),
    (congrArg (fun q=>q.tapeA) final).trans (zHeldA.trans eWritten),?_⟩
  · rw [final]
    change (run J.table (phaseSpliceView launch y) (6*N)).headA=_
    have actual : (run J.table (phaseSpliceView launch y) (6*N)).headA=
      e.headA-Int.ofNat (texActualRootLeftMeterSpanMaterial N [false,false,false]):=zA
    rw [actual,eA,span3,show Int.ofNat (6*N)=6*Int.ofNat N from Int.natCast_mul _ _]
    omega
  · change 4*N+(6*N+1)+6*N=16*N+1
    omega

end TwoTapes.Physical.Preparation
