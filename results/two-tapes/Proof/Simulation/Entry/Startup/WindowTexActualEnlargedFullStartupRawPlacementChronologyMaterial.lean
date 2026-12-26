module
public import WindowTexActualEnlargedFullStartupRawPrefixBridgeMaterial
public import WindowTexActualEnlargedOriginalQ0PlacementChronologyMaterial
public import WindowTexActualSelectedOriginalQ0DepositProducingModesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texActualFirstClockUniqueMaterial {n a b : Nat}
    (R : Nat→Configuration n a b) (gate : Fin n) (x y : Nat)
    (ex : ∀ t<x,(R t).state≠gate) (hx : (R x).state=gate)
    (ey : ∀ t<y,(R t).state≠gate) (hy : (R y).state=gate) : x=y := by
  apply Nat.le_antisymm
  · by_contra h
    exact ex y (by omega) hy
  · by_contra h
    exact ey x (by omega) hx

theorem texActualEnlargedFullStartupRawPlacementChronologyMaterial {n a b r p : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (parent : Table n (TexFixedSecondFullA r (UnitRulerB (ConsumedPackedB a))) (TexFixedArithFullB p b))
    (gate : Fin n)
    (seed : Configuration (n+116) (TexFixedSecondFullA r (UnitRulerB (ConsumedPackedB a))) (TexFixedArithFullB p b))
    (start k K s : Nat) (positive : 0<s) (kPos : 0<K)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA : Int→Prop) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let c:=run (phaseSpliceTable parent base gate (0:Fin 116)) seed start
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
    let q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    c.state=phaseSpliceOldMode 116 gate →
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
    let localSeed:=phaseSpliceView (0:Fin 116) c
    ∃ first,q50<first ∧ first≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
      extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
    let N:=146+(18+4*(k+1))+2+2+1+8
    let initial:=texWidthRepeatableOldView (p:=8)
      (texFixedActualOriginalExpandedSeedMaterial k (texFixedActualOriginalRefinedFin146Seed localSeed))
    let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let headerCut:=first+localPaid
    let placement:=4*(L+L)+1+(k+1)*(m+m)
    let cut:=headerCut+(placement+m+m)
    let T:=texActualSelectedExpandedArithmeticTable hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k
    let Q:=run T (phaseSpliceOldCfg 8 initial)
    let paid:=if e=0 then 2+s else u+u
    let final:=Q (cut+paid)
    let allocSeed:=phaseSpliceView (0:Fin 6) final
    let F := texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret
    let putFirst := texSelectedAllocatorNavPut ha0 hN hw ha hA hr true
    let putLater := texSelectedAllocatorNavPut ha0 hN hw ha hA hr false
    let lo := fun (w : Fin (8*(2*(p*(4*(4*(4*(4*(2*b))))))))) => rulerLowBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) w))
    let hi := fun (w : Fin (8*(2*(p*(4*(4*(4*(4*(2*b))))))))) => rulerHighBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) w))
    let ATable := texFrameSlotsCyclicTable K F putFirst putLater
      (fun w => lo (F.oldWord w)) (fun w => hi (F.oldWord w))
    let nominal := (2^u-1)*texFrameSlotsRuntimeMoreTicks K u m+texFrameSlotsRuntimeLastTicks K u m
    let endFrame := run ATable (texFrameSlotsCounterCfg K 0 allocSeed) nominal
    let entry:=texFrameSlotsCounterMode K (0:Fin 2) (0:Fin 6)
    let P:=phaseSpliceTable T ATable (phaseSpliceNewMode N (7:Fin 8)) entry
    let Full:=run P (phaseSpliceOldCfg (texFrameSlotsModeCount K) (phaseSpliceOldCfg 8 initial))
    let q:=146+(18+4*(k+1))
    let depositAt:=headerCut+placement
    ∃ allocPaid, 0<allocPaid ∧ allocPaid≤nominal ∧ nominal≤(K+11)*L ∧
    (∀ t<cut+paid+allocPaid,(Full t).state≠phaseSpliceNewMode (N+8) (texFrameSlotsPaidStop K)) ∧
    Full (cut+paid+allocPaid)=phaseSpliceNewCfg (N+8) endFrame ∧
    (Full (cut+paid+allocPaid)).state=texActualSelectedFullStartupRawStop k K ∧
    let beginShort:=headerCut+4*(L+L)+1
    let W0:=Bp+Int.ofNat (4*L+1)
    (∀ t≤beginShort,(Full t).state.val<146+18 ∨ q+4≤(Full t).state.val) ∧
    (∀ j≤k,∀ i<m,let t:=beginShort+j*(m+m)+i
      (Full t).headA=c.headA+Int.ofNat i ∧ (Full t).headB=W0+Int.ofNat (j*m+i) ∧
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hr ((Full t).tapeA ((Full t).headA))))=decide (i=0) ∧
      (Full (t+1)).state.val=146+18+4*j+(if i+1=m then 1 else 0)) ∧
    (∀ j≤k,∀ i<m,let v:=(Full (beginShort+j*(m+m)+m+i+1)).state.val
      146+18+4*j+2≤v ∧ v≤146+18+4*j+3) ∧
    (Full 0).headB≤Bp ∧ (Full depositAt).headB=B0 ∧
    (∀ t≤depositAt,(Full t).state.val<q ∨
      (q+4≤(Full t).state.val ∧ (Full t).state.val<q+13)) ∧
    (∀ i<m,(Full (depositAt+i)).headB=B0+Int.ofNat i ∧
      (Full (depositAt+i+1)).state.val=(if i+1=m then q+1 else q)) ∧
    (∀ t,depositAt+m<t→t≤cut+paid+allocPaid→
      (q+2≤(Full t).state.val ∧ (Full t).state.val<q+4) ∨ q+13≤(Full t).state.val) := by
  intro base c raw U L e u m Bp B0 Bc q50 atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant localSeed
  obtain ⟨first,late,clock,rest⟩ :=
    texActualEnlargedFullStartupRawPrefixBridgeMaterial ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
      parent gate seed start k K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  refine ⟨first,late,clock,?_⟩
  intro N initial localPaid headerCut placement cut T Q paid final allocSeed F putFirst putLater lo hi ATable nominal endFrame entry P Full q depositAt
  obtain ⟨allocPaid,allocPos,allocLe,allocBound,firstAlloc,finish,mode,same,headerEarly,headerHit,highPost⟩:=rest
  let W:=texFixedActualOriginalExpandedWidthTableMaterial hN hc hw ha hb hA hr hp hs hinner hB hbody hret base k
  let R:=run W initial
  let headerStop : Fin N:=⟨145,by dsimp [N]; omega⟩
  have actualEarly : ∀ t<headerCut,(R t).state≠headerStop := by
    intro t ht bad
    exact headerEarly t ht (congrArg Fin.val bad)
  have actualHit : (R headerCut).state=headerStop := Fin.ext headerHit
  obtain ⟨firstD,_,_,depRest⟩:=
    texActualEnlargedOriginalQ0PlacementChronologyMaterial hN hc hw ha hb hA hr hp hs hinner hB hbody hret
      parent gate seed start k s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit
  let headerD:=firstD+localPaid
  obtain ⟨earlyD,hitD,beforeD,rowsD,reverseD⟩:=depRest
  have dEarly : ∀ t<headerD,(R t).state≠headerStop := by
    intro t ht bad
    exact earlyD t ht (congrArg Fin.val bad)
  have dHit : (R headerD).state=headerStop := Fin.ext hitD
  have hD : headerD=headerCut := texActualFirstClockUniqueMaterial R headerStop headerD headerCut
    dEarly dHit actualEarly actualHit
  obtain ⟨firstDep,_,_,depositRest⟩:=
    texActualSelectedOriginalQ0DepositProducingModesMaterial hN hc hw ha hb hA hr hp hs hinner hB hbody hret
      parent gate seed start k s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit
  let headerDep:=firstDep+localPaid
  obtain ⟨earlyDep,hitDep,_,rowsDep,_,_,beforeDep,afterDep⟩:=depositRest
  have depDEarly : ∀ t<headerDep,(R t).state≠headerStop := by
    intro t ht bad
    exact earlyDep t ht (congrArg Fin.val bad)
  have depDHit : (R headerDep).state=headerStop := Fin.ext hitDep
  have depHD : headerDep=headerCut := texActualFirstClockUniqueMaterial R headerStop headerDep headerCut
    depDEarly depDHit actualEarly actualHit
  have rawPrefix (t : Nat) (ht : t≤cut) : Full t=
      phaseSpliceOldCfg (texFrameSlotsModeCount K) (phaseSpliceOldCfg 8 (R t)) := same t ht
  let beginShort:=headerCut+4*(L+L)+1
  have beforeCut : depositAt+m≤cut := by
    change headerCut+placement+m≤headerCut+(placement+m+m)
    rw [Nat.add_assoc headerCut placement m]
    exact Nat.add_le_add_left (Nat.le_add_right (placement+m) m) headerCut
  have shortEnd : beginShort+(k+1)*(m+m)=depositAt := by
    dsimp [beginShort,depositAt,placement]
    omega
  have rawBefore : ∀ t≤depositAt,(R t).state.val<q ∨
      (q+4≤(R t).state.val ∧ (R t).state.val<q+13) := by
    intro t ht
    exact beforeDep t (by change t≤headerDep+placement; rw [depHD]; exact ht)
  have rawRows : ∀ i<m,(R (depositAt+i)).headB=B0+Int.ofNat i ∧
      (R (depositAt+i+1)).state.val=(if i+1=m then q+1 else q) := by
    intro i hi
    have h:=rowsDep i hi
    change (R ((headerDep+placement)+i)).headB=B0+Int.ofNat i ∧
      (R ((headerDep+placement)+i+1)).state.val=(if i+1=m then q+1 else q) at h
    rw [depHD] at h
    exact h
  have rawAfter : ∀ t,depositAt+m<t→q+2≤(R t).state.val ∧ (R t).state.val<q+4 := by
    intro t ht
    exact afterDep t (by change headerDep+placement+m<t; rw [depHD]; exact ht)
  refine ⟨allocPaid,allocPos,allocLe,allocBound,firstAlloc,finish,mode,?_⟩
  intro beginShort' W0
  have startEq : beginShort'=beginShort := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    have within : t≤cut := by rw [startEq] at ht; omega
    have h:=beforeD t (by change t≤headerD+4*(L+L)+1; rw [hD]; exact ht)
    rw [rawPrefix t within]
    exact h
  · intro j hj i hi t
    have date : t=headerD+4*(L+L)+1+j*(m+m)+i := by dsimp [t,beginShort']; rw [hD]
    have bound : j*(m+m)+i+1≤(k+1)*(m+m) := by
      have h : (j+1)*(m+m)≤(k+1)*(m+m) := Nat.mul_le_mul_right (m+m) (Nat.succ_le_succ hj)
      rw [Nat.add_mul j 1 (m+m),Nat.one_mul] at h
      rw [Nat.add_assoc]
      exact (Nat.add_le_add_left (show i+1≤m+m by omega) _).trans h
    have within : t+1≤cut := by rw [date,hD]; omega
    have h:=rowsD j hj i hi
    change (R (headerD+4*(L+L)+1+j*(m+m)+i)).headA=_ ∧ _ at h
    rw [←date] at h
    rw [rawPrefix t (by omega),rawPrefix (t+1) within]
    exact h
  · intro j hj i hi
    dsimp only
    let t:=beginShort'+j*(m+m)+m+i+1
    have bound : j*(m+m)+m+i+1≤(k+1)*(m+m) := by
      have h : (j+1)*(m+m)≤(k+1)*(m+m) := Nat.mul_le_mul_right (m+m) (Nat.succ_le_succ hj)
      rw [Nat.add_mul j 1 (m+m),Nat.one_mul] at h
      rw [Nat.add_assoc (j*(m+m)) m i,Nat.add_assoc]
      exact (Nat.add_le_add_left (show m+i+1≤m+m by omega) _).trans h
    have within : t≤cut := by dsimp [t]; rw [startEq]; omega
    have date : t=headerD+4*(L+L)+1+j*(m+m)+m+i+1 := by dsimp [t,beginShort']; rw [hD]
    have h:=reverseD j hj i hi
    change 146+18+4*j+2≤(R (headerD+4*(L+L)+1+j*(m+m)+m+i+1)).state.val ∧
      (R (headerD+4*(L+L)+1+j*(m+m)+m+i+1)).state.val≤146+18+4*j+3 at h
    rw [←date] at h
    change 146+18+4*j+2≤(Full t).state.val ∧ (Full t).state.val≤146+18+4*j+3
    rw [rawPrefix t within]
    change 146+18+4*j+2≤(R t).state.val ∧ (R t).state.val≤146+18+4*j+3
    exact h
  · rw [rawPrefix 0 (Nat.zero_le _)]
    change c.headB≤Bp
    dsimp [Bp]
    have nn : 0≤Int.ofNat s := Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  · rw [rawPrefix depositAt (by omega)]
    change (R depositAt).headB=B0
    have h:=(rawRows 0 (Nat.two_pow_pos e)).1
    simpa only [Nat.add_zero,Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using h
  · intro t ht
    rw [rawPrefix t (by omega)]
    exact rawBefore t ht
  · intro i hi
    have when : depositAt+i+1≤cut := by omega
    rw [rawPrefix (depositAt+i) (by omega),rawPrefix (depositAt+i+1) when]
    exact rawRows i hi
  · intro t low high
    by_cases within : t≤cut
    · rw [rawPrefix t within]
      exact Or.inl (rawAfter t low)
    · exact Or.inr (highPost t (Nat.lt_of_not_ge within) high)

end TwoTapes.Physical.Preparation
