module
public import WindowTexActualSelectedFullStartupOuterDepositModesMaterial
public import WindowTexActualSelectedPositiveIngressClockCapMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Bound the already observed first allocator stop of the literal outer startup on the same physical entering words. The native raw measured first and allocator bounds give a first hit; deterministic first-stop uniqueness identifies its clock with the actual timeline. No independently elected child or elapsed equality. -/
theorem texActualSelectedFullStartupOuterKnownStopBillCapMaterial {q a b r p g : Nat} (hg : 0<g)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (entry : Configuration q (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (k K s : Nat) (positive : 0<s) (kPos : 0<K)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA : Int→Prop) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let localSeed:=phaseSpliceView (0:Fin 116) entry
    let c:=texActualSelectedOuterStartupProject hg localSeed
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let L:=2^s
    let e:=texShortExponent s
    let u:=texShortScale s
    let m:=2^e
    let Bp:=c.headB+Int.ofNat s
    let B0:=Bp+Int.ofNat (4*L+1+((k+1)*m-1))
    let Bc:=Bp+Int.ofNat (4*L+1+(k+2)*m)
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    unaryCountHeader U c.tapeB c.headB s →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    (∀ i≤4*L+1+((k+1)*m-1),ownsB (Bp+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    (∀ i<u,arithB (texSelectedArithReverseAddress (Bc-2) i)) →
    (∀ i<K*L, ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i)) →
    let T:=texActualSelectedFullStartupOuterTable hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
    let R:=run T (texActualSelectedFullStartupOuterSeed k K localSeed)
    ∀ observed:Nat,
    (∀ t<observed,(R t).state≠texActualSelectedFullStartupRawStop k K) →
    (R observed).state=texActualSelectedFullStartupRawStop k K →
    let cornerAt:=observed+1+(K*L+((if K%2=0 then 1 else m)+1))
    let bpPaid:=1+((k+2)*(m+m)+4*(L+L))+(s+1)
    cornerAt+(bpPaid+1)≤(4*k+2*K+115)*L := by
  intro base localSeed c raw U L e u m Bp B0 Bc _q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant T R observed firstObserved hitObserved cornerAt bpPaid
  let zeroParent : Table 1 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b) :=
    fun q x y=>⟨q,x,y,.stay,.stay⟩
  let zeroStart : Configuration (1+116) (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b) :=
    ⟨phaseSpliceOldMode 116 (0:Fin 1),c.tapeA,c.tapeB,c.headA,c.headB⟩
  obtain ⟨first,_late,firstCap,rest⟩:=texActualSelectedFullStartupRawDepositModesMaterial ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
    zeroParent (0:Fin 1) zeroStart 0 k K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
    rfl header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
  let placement:=4*(L+L)+1+(k+1)*(m+m)
  let cut:=first+localPaid+(placement+m+m)
  let paid:=if e=0 then 2+s else u+u
  obtain ⟨allocPaid,_pos,allocLe,allocBound,earlier,_finish,rawHit,_startB,_atCut,_pre,_dep,_post⟩:=rest
  let total:=cut+paid+allocPaid
  let Q:=run (texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K)
    (texActualSelectedFullStartupRawSeed k K c)
  have transport (t:Nat):texActualSelectedOuterStartupProject hg (R t)=Q t:=
    (texActualSelectedFullStartupOuterRun hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K localSeed t).1
  have states (t:Nat):(R t).state=(Q t).state:=congrArg Configuration.state (transport t)
  have earlierActual (t:Nat)(ht:t<total):(R t).state≠texActualSelectedFullStartupRawStop k K:=by
    intro hit
    have rawEarlier:(Q t).state≠texActualSelectedFullStartupRawStop k K:=earlier t ht
    exact rawEarlier ((states t).symm.trans hit)
  have reached:(R total).state=texActualSelectedFullStartupRawStop k K:=(states total).trans rawHit
  have same:observed=total:=Nat.le_antisymm
    (Nat.le_of_not_gt (fun h=>firstObserved total h reached))
    (Nat.le_of_not_gt (fun h=>earlierActual observed h hitObserved))
  have cap:=texActualSelectedPositiveIngressClockCapMaterial k K s first allocPaid positive firstCap (allocLe.trans allocBound)
  have typed:total+1+(K*L+((if K%2=0 then 1 else m)+1))+(bpPaid+1)≤(4*k+2*K+115)*L:=cap
  change observed+1+(K*L+((if K%2=0 then 1 else m)+1))+(bpPaid+1)≤(4*k+2*K+115)*L
  rw [same]
  exact typed

end TwoTapes.Physical.Preparation
