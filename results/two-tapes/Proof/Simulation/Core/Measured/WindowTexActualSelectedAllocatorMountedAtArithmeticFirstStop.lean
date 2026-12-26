module
public import WindowTexActualSelectedAllocatorAtArithmeticSeed
public import WindowTexActualSelectedAllocatorFirstStop
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual selected cyclic bank is mounted at the host's real first
producing stop. The original host run is not reconstructed or replayed
as another machine. The true first halt alone is charged. -/
theorem texActualSelectedAllocatorMountedAtArithmeticFirstStop {n a b r p : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (K s : Nat) (positive : 0<s) (kPos : 0<K)
    (host : Table n (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) (gate : Fin n)
    (initial : Configuration n (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) (cut : Nat)
    (B0 : Int) (ownsA ownsB navA scratchB : Int → Prop) :
    let R:=run host initial
    let here:=R cut
    let seed:=phaseSpliceView (0:Fin 6) here
    here.state=gate → (∀ t<cut,(R t).state≠gate) →
    let F := texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret
    let putFirst := texSelectedAllocatorNavPut ha0 hN hw ha hA hr true
    let putLater := texSelectedAllocatorNavPut ha0 hN hw ha hA hr false
    let oldA := texSelectedAllocatorProtectedA ha0 hN hw ha hA hr
    let lo := fun (w : Fin (8*(2*(p*(4*(4*(4*(4*(2*b))))))))) => rulerLowBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) w))
    let hi := fun (w : Fin (8*(2*(p*(4*(4*(4*(4*(2*b))))))))) => rulerHighBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) w))
    let u := texShortScale s
    let m := (2:Nat)^texShortExponent s
    (∀ i<u, F.digit (seed.tapeB (seed.headB+Int.ofNat i))=false) →
    (∀ i<u, let w := seed.tapeB (seed.headB+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) →
    seed.headB+Int.ofNat (u-1)=B0+Int.ofNat (m-1) →
    (∀ i<K*(2^s), ownsA (seed.headA+Int.ofNat i) ∧ navA (seed.headA+Int.ofNat i)) →
    (∀ i<m, ownsB (B0+Int.ofNat i)) →
    (∀ i<u, ownsB (seed.headB+Int.ofNat i) ∧ scratchB (seed.headB+Int.ofNat i)) →
    (∀ i<m, unitRulerBits (texFixedSecondBRead hb hp hB hbody hret (seed.tapeB (B0+Int.ofNat i)))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m))) →
    let T := texFrameSlotsCyclicTable K F putFirst putLater
      (fun w => lo (F.oldWord w)) (fun w => hi (F.oldWord w))
    let paid := (2^u-1)*texFrameSlotsRuntimeMoreTicks K u m+texFrameSlotsRuntimeLastTicks K u m
    let endFrame := run T (texFrameSlotsCounterCfg K 0 seed) paid
    let entry:=texFrameSlotsCounterMode K (0:Fin 2) (0:Fin 6)
    let P:=phaseSpliceTable host T gate entry
    let Q:=run P (phaseSpliceOldCfg (texFrameSlotsModeCount K) initial)
    ∃ first, 0<first ∧ first≤paid ∧ paid≤(K+11)*(2^s) ∧
    (∀ t≤cut,Q t=phaseSpliceOldCfg (texFrameSlotsModeCount K) (R t)) ∧
    (∀ t,0<t→t≤first→Q (cut+t)=phaseSpliceNewCfg n (run T (texFrameSlotsCounterCfg K 0 seed) t)) ∧
    (∀ t<cut+first,(Q t).state≠phaseSpliceNewMode n (texFrameSlotsPaidStop K)) ∧
    Q (cut+first)=phaseSpliceNewCfg n endFrame ∧
    endFrame.state=texFrameSlotsPaidStop K ∧
    endFrame.headA=seed.headA+Int.ofNat (K*(2^s)-1) ∧
    endFrame.headB=texSlotKNavAnchor B0 m K ∧
    (∀ z, oldA (endFrame.tapeA z)=oldA (seed.tapeA z)) ∧
    (∀ z, z<seed.headA ∨ seed.headA+Int.ofNat (K*(2^s))≤z → endFrame.tapeA z=seed.tapeA z) ∧
    (∀ z, F.oldWord (endFrame.tapeB z)=F.oldWord (seed.tapeB z)) ∧
    (∀ z, (∀ i<u, z≠seed.headB+Int.ofNat i) → endFrame.tapeB z=seed.tapeB z) ∧
    TexFrameSlotsActualPaintedGuides K m putFirst putLater seed (2^u) endFrame := by
  intro R here seed hit before F putFirst putLater oldA lo hi u m digits marks aligned frameA shortB arithB shortChart T paid endFrame entry P Q
  obtain ⟨bound,halt,headA,headB,heldA,rawA,heldB,rawB,paint⟩ :=
    texActualSelectedAllocatorAtArithmeticSeed ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret
      K s positive kPos seed rfl B0 ownsA ownsB navA scratchB digits marks aligned frameA shortB arithB shortChart
  obtain ⟨first,le,atStop,early,finish⟩ := texActualSelectedAllocatorFirstStop K F putFirst putLater
    (fun w=>lo (F.oldWord w)) (fun w=>hi (F.oldWord w)) (texFrameSlotsCounterCfg K 0 seed) paid halt
  have firstPos : 0<first := by
    by_contra bad
    have z : first=0 := by omega
    rw [z] at atStop
    have v := congrArg Fin.val atStop
    change 0=texFrameSlotsAux K+2 at v
    omega
  obtain ⟨oldPart,newPart⟩ := runPhaseSpliceAtFirst host T gate entry initial cut hit before
  have same (t : Nat) (pos : 0<t) : Q (cut+t)=phaseSpliceNewCfg n (run T (texFrameSlotsCounterCfg K 0 seed) t) := by
    have got:=newPart (t-1)
    rw [show t-1+1=t by omega] at got
    exact got
  have firstMounted : ∀ t<cut+first,(Q t).state≠phaseSpliceNewMode n (texFrameSlotsPaidStop K) := by
    intro t ht bad
    by_cases old : t≤cut
    · have eq : Q t=phaseSpliceOldCfg (texFrameSlotsModeCount K) (R t) := oldPart t old
      rw [eq] at bad
      have val:=congrArg Fin.val bad
      change (R t).state.val=n+(texFrameSlotsPaidStop K).val at val
      have cap:=(R t).state.isLt
      omega
    · have sameTime : Q t=phaseSpliceNewCfg n (run T (texFrameSlotsCounterCfg K 0 seed) (t-cut)) := by
        calc
          Q t=Q (cut+(t-cut)) := congrArg Q (by omega)
          _=_ := same (t-cut) (by omega)
      rw [sameTime] at bad
      have mode : (run T (texFrameSlotsCounterCfg K 0 seed) (t-cut)).state=texFrameSlotsPaidStop K :=
        Fin.ext (Nat.add_left_cancel (congrArg Fin.val bad))
      exact early (t-cut) (by omega) mode
  have atEnd : Q (cut+first)=phaseSpliceNewCfg n endFrame := (same first firstPos).trans
    (congrArg (phaseSpliceNewCfg n) finish)
  exact ⟨first,firstPos,le,bound,oldPart,(fun t ht _=>same t ht),firstMounted,atEnd,
    halt,headA,headB,heldA,rawA,heldB,rawB,paint⟩

end TwoTapes.Physical.Preparation
