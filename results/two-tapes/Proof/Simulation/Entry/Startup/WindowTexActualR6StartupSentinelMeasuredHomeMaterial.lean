module
public import WindowTexActualR6StartupSentinelAddressesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Terminal correspondence through the two actual sentinel
projections: the old raw home seek has reached mode1 exactly
when the literal producer-entry bank has reached mode3. -/
theorem texActualSentinelEntryTerminalIffMaterial :
    ∀ i : Fin 4,texRefinedSentinelAHomeMode (texActualSentinelEntryOldMode i)=1 ↔ i=3 := by
  decide

/-- The real selected startup producer executes the actual reverse
A-home sentinel rows in its containing fixed table. The actual
raw A1 chart determines the complete measured scan, including its
last confirmation. Native two-layer projection gives the old
raw run and the actual mount gives all full physical prefixes;
the newly written outer A marker is NOT asserted unchanged.
No first-hit, callback, future configuration, or separate
physical table row premise is supplied. -/
theorem texActualR6StartupSentinelMeasuredHomeMaterial {q a b : Nat} (opening closing : Nat)
    (W : TexActualR6CoreWidthsMaterial) (allocatorStop : Fin W.startupModes)
    (coreEpoch : Table ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing) (2*a) b)
    (home low : Fin a→Bool)
    (c : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1) (2*a) b)
    (len : Nat) (positive : 0<len) (A1 : Int)
    (atProducer : c.state=Fin.castSucc (texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop))
    (atA : c.headA=A1+Int.ofNat (len-1))
    (chart : ∀ i<len,home (stationarySlotOld (by decide : 0<2) (c.tapeA (A1+Int.ofNat i)))=decide (i=0))
    (ownsA ownsB : Int→Prop) (park : ownsB c.headB)
    (lease : ∀ i<len,ownsA (A1+Int.ofNat i)) :
    let producer:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualR6StartupSentinelTableMaterial opening closing W allocatorStop coreEpoch home low
    let seed : Configuration 4 (2*a) b:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let localRun:=run (texActualSentinelEntryTable home low) seed
    let G:=run S c
    (∀ t≤len,G t=texActualProducerSentinelMountCfg producer live done (localRun t)) ∧
    (∀ t<len,(localRun t).state≠3) ∧ (localRun len).state=3 ∧
    (G len).state=Fin.castSucc done ∧ (G len).headA=A1 ∧ (G len).headB=c.headB ∧
    (∀ t≤len,(∀ z,stationarySlotOld (by decide : 0<2) ((G t).tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
      (G t).tapeB=c.tapeB ∧ ownsA (G t).headA ∧ ownsB (G t).headB) := by
  intro producer live done S seed localRun G
  let rawSeed:=texRefinedSentinelAHomeProject (texActualSentinelEntryProject seed)
  let rawRun:=run (texActualParkedASeekMaterial (b:=b) home .reverse) rawSeed
  have addr (i : Nat) (hi:i<len) : SeekSide.aColumn .a .reverse rawSeed.headA i=A1+Int.ofNat (len-1-i) := by
    change c.headA-Int.ofNat i=_
    rw [atA]
    simp only [Int.ofNat_eq_natCast]
    omega
  have markers (i : Nat) (hi:i<len) :
      seekSees .a home (fun _ : Fin b=>false)
        (rawSeed.tapeA (SeekSide.aColumn .a .reverse rawSeed.headA i))
        (rawSeed.tapeB (SeekSide.bColumn .a .reverse rawSeed.headB i))=decide (i+1=len) := by
    change home (stationarySlotOld (by decide : 0<2) (c.tapeA (SeekSide.aColumn .a .reverse rawSeed.headA i)))=_
    rw [addr i hi,chart _ (by omega)]
    have eq : len-1-i=0 ↔ i+1=len := by omega
    exact decide_eq_decide.mpr eq
  have aLease (i : Nat) (hi:i<len) : ownsA (SeekSide.aColumn .a .reverse rawSeed.headA i) := by
    rw [addr i hi]
    exact lease _ (by omega)
  have bLease (i : Nat) (_:i<len) : ownsB (SeekSide.bColumn .a .reverse rawSeed.headB i) := park
  obtain ⟨fields,early,hit⟩:=runTaggedSeek .a .reverse home (fun _ : Fin b=>false) rawSeed len positive rfl
    markers ownsA ownsB aLease bLease
  have proj (t : Nat) : texRefinedSentinelAHomeProject (texActualSentinelEntryProject (localRun t))=rawRun t := by
    have e:=texActualSentinelEntryRunProjects home low seed t
    have f:=texRefinedSentinelAHomeRunProjects home low (texActualSentinelEntryProject seed) t
    exact (congrArg texRefinedSentinelAHomeProject e).trans f
  have past : ∀ t<len,(localRun t).state≠3 := by
    intro t ht bad
    have p:=congrArg Configuration.state (proj t)
    change texRefinedSentinelAHomeMode (texActualSentinelEntryOldMode (localRun t).state)=(rawRun t).state at p
    have early0 : (rawRun t).state=0 := early t ht
    have late := (texActualSentinelEntryTerminalIffMaterial (localRun t).state).2 bad
    exact (by decide : (0:Fin 2)≠1) (early0.symm.trans (p.symm.trans late))
  have localHit : (localRun len).state=3 := by
    have p:=congrArg Configuration.state (proj len)
    change texRefinedSentinelAHomeMode (texActualSentinelEntryOldMode (localRun len).state)=(rawRun len).state at p
    exact (texActualSentinelEntryTerminalIffMaterial (localRun len).state).1 (p.trans hit)
  have eqSeed : c=texActualProducerSentinelMountCfg producer live done seed := by
    change c=⟨Fin.castSucc producer,c.tapeA,c.tapeB,c.headA,c.headB⟩
    cases c
    simp_all
    rfl
  have mounted : ∀ t≤len,G t=texActualProducerSentinelMountCfg producer live done (localRun t) := by
    intro t ht
    change run S c t=_
    rw [eqSeed]
    exact texActualProducerSentinelMountedRun coreEpoch producer live done home low seed t
      (fun n hn=>past n (Nat.lt_of_lt_of_le hn ht))
  have endRaw:=fields len (Nat.le_refl _)
  have rawA : (rawRun len).headA=A1 := by
    have h : (rawRun len).headA=SeekSide.aColumn .a .reverse rawSeed.headA (min len (len-1)) := endRaw.2.1
    rw [Nat.min_eq_right (by omega : len-1≤len),addr _ (by omega)] at h
    rw [Nat.sub_self] at h
    change (rawRun len).headA=A1+0 at h
    rw [Int.add_zero] at h
    exact h
  have endA : (G len).headA=A1 := by
    rw [mounted len (Nat.le_refl _)]
    change (localRun len).headA=A1
    exact (congrArg Configuration.headA (proj len)).trans rawA
  have endB : (G len).headB=c.headB := by
    rw [mounted len (Nat.le_refl _)]
    change (localRun len).headB=c.headB
    have h : (rawRun len).headB=c.headB := endRaw.2.2.1
    exact (congrArg Configuration.headB (proj len)).trans h
  refine ⟨mounted,past,localHit,?_,endA,endB,?_⟩
  · rw [mounted len (Nat.le_refl _)]
    change texActualProducerSentinelMode producer live done (localRun len).state=Fin.castSucc done
    rw [localHit]
    rfl
  · intro t ht
    rw [mounted t ht]
    have f:=fields t ht
    have hp:=proj t
    have aEcho : ∀ z,stationarySlotOld (by decide : 0<2) ((localRun t).tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z) := by
      intro z
      have h:=congrArg (fun x : Configuration 2 a b=>x.tapeA z) hp
      exact h.trans (congrFun f.2.2.2.1 z)
    have bEcho : (localRun t).tapeB=c.tapeB := (congrArg Configuration.tapeB hp).trans f.2.2.2.2.1
    have ae : (localRun t).headA=(rawRun t).headA := congrArg Configuration.headA hp
    have be : (localRun t).headB=(rawRun t).headB := congrArg Configuration.headB hp
    exact ⟨aEcho,bEcho,ae.symm ▸ f.2.2.2.2.2.1,be.symm ▸ f.2.2.2.2.2.2⟩

end TwoTapes.Physical.Preparation
