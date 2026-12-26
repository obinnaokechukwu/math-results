module
public import WindowTexActualRootOneLengthMeterMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

structure TexActualRootLeftMeterFoldBankMaterial (a b : Nat) where
  count : Nat
  table : Table count a b
  enter : Configuration 2 a b → Configuration count a b
  stop : Fin count

/-- True selects a one-N left drive, false a two-N drive.
Each constituent uses two paid B strokes. This list is a
fixed controller constant; the recursive extension appends
the current entry after the literal tail's controller. -/
def texActualRootLeftMeterFoldBankMaterial {a b : Nat} (low high : Fin b→Bool) :
    List Bool→TexActualRootLeftMeterFoldBankMaterial a b
  | []=>⟨2,fun q x y=>⟨q,x,y,.stay,.stay⟩,id,0⟩
  | one::rest=>
    let old:=texActualRootLeftMeterFoldBankMaterial (a:=a) low high rest
    let next:=if one then texActualRootOneLengthMeterTableMaterial (a:=a) low high else texActualRootRadiusMeterTableMaterial (a:=a) low high
    ⟨old.count+4,phaseSpliceTable old.table next old.stop 0,
      fun c=>phaseSpliceOldCfg 4 (old.enter c),phaseSpliceNewMode old.count 3⟩

def texActualRootLeftMeterPaidMaterial (N : Nat) : List Bool→Nat
  | []=>0
  | _::rest=>texActualRootLeftMeterPaidMaterial N rest+(N+N)

def texActualRootLeftMeterSpanMaterial (N : Nat) : List Bool→Nat
  | []=>0
  | one::rest=>texActualRootLeftMeterSpanMaterial N rest+(if one then N else N+N)

theorem texActualRootLeftMeterFoldMaterial {a b : Nat}
    (low high : Fin b→Bool) (c : Configuration 2 a b) (N : Nat) (positive : 0<N) (entry : c.state=0)
    (itinerary : List Bool)
    (chart : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N))
    (ownsA ownsB : Int→Prop)
    (grantA : ∀ i≤texActualRootLeftMeterSpanMaterial N itinerary,ownsA (c.headA-Int.ofNat i))
    (grantB : ∀ i<N,ownsB (c.headB+Int.ofNat i)) :
    let F:=texActualRootLeftMeterFoldBankMaterial (a:=a) low high itinerary
    let paid:=texActualRootLeftMeterPaidMaterial N itinerary
    let out:=run F.table (F.enter c) paid
    TexEpochMeasuredBankCut F.table (F.enter c) paid F.stop ownsA ownsB ∧
    out.headA=c.headA-Int.ofNat (texActualRootLeftMeterSpanMaterial N itinerary) ∧
    out.headB=c.headB ∧ out.tapeA=c.tapeA ∧ out.tapeB=c.tapeB :=by
  induction itinerary with
  | nil =>
    intro F paid out
    have zero : paid=0:=rfl
    have endEq : out=c:=rfl
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
    · intro t ht
      rw [zero] at ht
      exact (Nat.not_lt_zero t ht).elim
    · change out.state=F.stop
      rw [endEq]
      exact entry
    · intro t ht
      have eq : t=0:=by rw [zero] at ht; omega
      subst t
      change ownsA c.headA ∧ ownsB c.headB
      have atA:=grantA 0 (Nat.zero_le _)
      have atB:=grantB 0 positive
      exact ⟨by simpa using atA,by simpa using atB⟩
    · rw [endEq]
      change c.headA=c.headA-0
      exact (Int.sub_zero _).symm
    · rw [endEq]
    · rw [endEq]
    · rw [endEq]
  | cons one rest ih =>
    intro F paid out
    let old:=texActualRootLeftMeterFoldBankMaterial (a:=a) low high rest
    let oldPaid:=texActualRootLeftMeterPaidMaterial N rest
    let span:=texActualRootLeftMeterSpanMaterial N rest
    let extra:=if one then N else N+N
    let x:=run old.table (old.enter c) oldPaid
    let d:=phaseSpliceView (0:Fin 2) x
    have spanEq : texActualRootLeftMeterSpanMaterial N (one::rest)=span+extra:=rfl
    have before (i : Nat) (hi : i≤span) : ownsA (c.headA-Int.ofNat i) :=
      grantA i (by rw [spanEq]; omega)
    obtain ⟨first,xA,xB,xHeldA,xHeldB⟩:=ih before
    have dA : d.headA=c.headA-Int.ofNat span:=xA
    have dB : d.headB=c.headB:=xB
    have dHeldA : d.tapeA=c.tapeA:=xHeldA
    have dHeldB : d.tapeB=c.tapeB:=xHeldB
    have dChart : ∀ i<N,let w:=d.tapeB (d.headB+Int.ofNat i);
        low w=decide (i=0) ∧ high w=decide (i+1=N):=by
      intro i hi
      rw [dHeldB,dB]
      exact chart i hi
    have nextGrant (i : Nat) (hi : i≤extra) : ownsA (d.headA-Int.ofNat i) :=by
      rw [dA]
      have addr : c.headA-Int.ofNat span-Int.ofNat i=c.headA-Int.ofNat (span+i):=by
        rw [show Int.ofNat (span+i)=Int.ofNat span+Int.ofNat i from Int.natCast_add _ _]
        omega
      rw [addr]
      exact grantA _ (by rw [spanEq]; omega)
    let V:=if one then texActualRootOneLengthMeterTableMaterial (a:=a) low high else texActualRootRadiusMeterTableMaterial (a:=a) low high
    let y:=run V (phaseSpliceOldCfg 2 d) (N+N)
    have result : TexEpochMeasuredBankCut V (phaseSpliceOldCfg 2 d) (N+N) 3 ownsA ownsB ∧
        y.tapeA=d.tapeA ∧ y.tapeB=d.tapeB ∧ y.headA=d.headA-Int.ofNat extra ∧ y.headB=d.headB :=by
      cases one
      · exact texActualRootRadiusMeterMeasuredMaterial low high d N positive rfl dChart
          ownsA ownsB (fun i hi=>by rw [dB]; exact grantB i hi) nextGrant
      · exact texActualRootOneLengthMeterMeasuredMaterial low high d N positive rfl dChart
          ownsA ownsB (fun i hi=>by rw [dB]; exact grantB i hi) nextGrant
    obtain ⟨localCut,yTapeA,yTapeB,yA,yB⟩:=result
    have second : TexEpochMeasuredBankCut V (phaseSpliceView (0:Fin 4) x) (N+N) 3 ownsA ownsB:=localCut
    have pos : 0<N+N:=by omega
    obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend old.table V (old.enter c) oldPaid (N+N) old.stop 0 3
      ownsA ownsB first second pos
    have final : out=phaseSpliceNewCfg old.count y:=last
    refine ⟨cut,?_,(congrArg (fun q=>q.headB) final).trans (yB.trans dB),
      (congrArg (fun q=>q.tapeA) final).trans (yTapeA.trans dHeldA),
      (congrArg (fun q=>q.tapeB) final).trans (yTapeB.trans dHeldB)⟩
    rw [final]
    change y.headA=_
    rw [yA,dA,spanEq,show Int.ofNat (span+extra)=Int.ofNat span+Int.ofNat extra from Int.natCast_add _ _]
    omega

end TwoTapes.Physical.Preparation
