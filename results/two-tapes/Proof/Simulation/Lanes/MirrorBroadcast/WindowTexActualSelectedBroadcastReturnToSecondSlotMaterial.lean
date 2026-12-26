module
public import WindowTexActualRetainedCapturesAndRewindsMaterial
public import WindowTexActualMovingPadTwoTerminalsMaterial
public import WindowTexActualBroadcastCohortOrdinaryReplayMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual two original read-only rulers, on the chosen A
carrier: return left to the unique genuine frame origin, then
cross the first parent slot to A2. B remains parked throughout.
No runtime lane or slot count occurs in the controller. -/
def texActualSelectedBroadcastReturnToSecondSlotTableMaterial {p a b : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p) :
    Table 4 (TexActualSuccessShiftA p a) b :=
  let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
  let origin:=texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
  let high:=fun w=>rulerHighBit (unitRulerBits (nav w))
  let left:=signedRulerDriveTable (b:=b) origin .left .stay false
  let right:=signedRulerDriveTable (b:=b) high .right .stay false
  fun q x y=>
    match q.val with
    | 0 => let u:=left 0 x y
           ⟨if u.state=0 then 0 else 1,u.writeA,u.writeB,u.moveA,u.moveB⟩
    | 1 => let u:=right 0 x y
           ⟨if u.state=0 then 1 else 2,u.writeA,u.writeB,u.moveA,u.moveB⟩
    | 2 => ⟨3,x,y,.right,.stay⟩
    | _ => ⟨q,x,y,.stay,.stay⟩

/-- The actual measured cursor renewal used between the fixed
lane cohorts. The old origin and first-slot high charts are
protected by both prior real cohort row observers. The proof
charges the true traversal of the whole active A bank, not
a reseed at A2; no tape word is changed. -/
theorem texActualSelectedBroadcastReturnToSecondSlotMaterial {p a b : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (c : Configuration 4 (TexActualSuccessShiftA p a) b)
    (entry : c.state=0) (A1 : Int) (width N : Nat) (wp : 0<width)
    (pose : c.headA=A1+Int.ofNat ((N+1)*width))
    (originChart : ∀ i≤(N+1)*width,
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (c.tapeA (A1+Int.ofNat i))=decide (i=0))
    (highChart : ∀ i<width,
      rulerHighBit (unitRulerBits
        (texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA (A1+Int.ofNat i))))=decide (i+1=width))
    (ownsA ownsB : Int → Prop)
    (leaseA : ∀ i≤(N+1)*width,ownsA (A1+Int.ofNat i))
    (leaseB : ownsB c.headB) :
    let T := texActualSelectedBroadcastReturnToSecondSlotTableMaterial (b:=b) h0 hN hw ha hA hp
    let paid := (N+1)*width+1+width+1
    let y := run T c paid
    (∀ t<paid,(run T c t).state≠(3:Fin 4)) ∧
    y=⟨3,c.tapeA,c.tapeB,A1+Int.ofNat width,c.headB⟩ ∧
    (∀ t≤paid,ownsA (run T c t).headA ∧ ownsB (run T c t).headB) := by
  intro T paid y
  let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
  let origin:=texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
  let high:=fun w=>rulerHighBit (unitRulerBits (nav w))
  let left:=signedRulerDriveTable (b:=b) origin .left .stay false
  let right:=signedRulerDriveTable (b:=b) high .right .stay false
  let span:=(N+1)*width
  let u:=span+1
  let first : Configuration 2 _ _:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
  let second : Configuration 2 _ _:=⟨0,c.tapeA,c.tapeB,A1,c.headB⟩
  let embed:=fun (v : Configuration 2 (TexActualSuccessShiftA p a) b) (live done : Fin 4)=>
    (⟨if v.state=0 then live else done,v.tapeA,v.tapeB,v.headA,v.headB⟩ : Configuration 4 _ _)
  have up : 0<u := by dsimp [u]; omega
  have widthLe : width≤span := by
    unfold span
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have address (i : Nat) (hi : i<u) :
      signedRulerAddress first.headA .left i=A1+Int.ofNat (span-i) := by
    change signedRulerAddress c.headA .left i=_
    rw [pose]
    change signedRulerAddress (A1+Int.ofNat span) .left i=_
    have hle : i≤span := by dsimp [u] at hi; omega
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul,Int.ofNat_eq_natCast,Int.natCast_sub hle]
    omega
  have chart (i : Nat) (hi : i<u) :
      origin (first.tapeA (signedRulerAddress first.headA .left i))=decide (i+1=u) := by
    rw [address i hi]
    change origin (c.tapeA (A1+Int.ofNat (span-i)))=_
    exact (originChart _ (by omega)).trans (decide_eq_decide.mpr (by dsimp [u] at hi ⊢; omega))
  have leftA (i : Nat) (hi : i<u) : ownsA (signedRulerAddress first.headA .left i) := by
    rw [address i hi]
    exact leaseA _ (by omega)
  have leftB (i : Nat) (_ : i≤(if false then u else u-1)) :
      ownsB (signedRulerAddress first.headB .stay i) := by
    change ownsB (signedRulerAddress c.headB .stay i)
    simpa [signedRulerAddress,Motion.delta] using leaseB
  obtain ⟨lEarly,lEnd,lVisits⟩ := signedRulerDriveRun origin .left .stay false first u up rfl
    chart ownsA ownsB leftA leftB
  have exactLeft : run left first u=⟨1,c.tapeA,c.tapeB,A1,c.headB⟩ := by
    rw [show run left first u=run (signedRulerDriveTable (b:=b) origin .left .stay false) first u from rfl,lEnd]
    change (⟨1,c.tapeA,c.tapeB,signedRulerAddress first.headA .left (u-1),
      signedRulerAddress c.headB .stay (u-1)⟩ : Configuration 2 _ _)=_
    rw [address _ (by omega)]
    have z : span-(u-1)=0 := by dsimp [u]; omega
    simp [z,signedRulerAddress,Motion.delta]
  have seed : embed first 0 1=c := by
    cases c with
    | mk state tapeA tapeB headA headB =>
      change state=0 at entry
      subst state
      rfl
  have leftPhase (t : Nat) (ht : t≤u) :
      run T c t=embed (run left first t) 0 1 := by
    calc
      run T c t=run T (embed first 0 1) t := congrArg (fun v=>run T v t) seed.symm
      _=embed (run left first t) 0 1 :=
        texActualMovingMappedBankReplayMaterial left T (fun i=>if i=0 then 0 else 1) (fun i=>i=0)
          (by intro i hi x y; subst i; rfl) first u (fun i hi=>congrArg Configuration.state (lEarly i hi)) t ht
  have rightChart (i : Nat) (hi : i<width) :
      high (second.tapeA (signedRulerAddress second.headA .right i))=decide (i+1=width) := by
    simpa [second,high,signedRulerAddress,Motion.delta] using highChart i hi
  have rightA (i : Nat) (hi : i<width) : ownsA (signedRulerAddress second.headA .right i) := by
    simpa [second,signedRulerAddress,Motion.delta] using leaseA i (Nat.le_trans hi.le widthLe)
  have rightB (i : Nat) (_ : i≤(if false then width else width-1)) :
      ownsB (signedRulerAddress second.headB .stay i) := by
    simpa [second,signedRulerAddress,Motion.delta] using leaseB
  obtain ⟨rEarly,rEnd,rVisits⟩ := signedRulerDriveRun high .right .stay false second width wp rfl
    rightChart ownsA ownsB rightA rightB
  have turn : run T c u=embed second 1 2 := by
    rw [leftPhase u (Nat.le_refl _),exactLeft]
    rfl
  have rightPhase (t : Nat) (ht : t≤width) :
      run T c (u+t)=embed (run right second t) 1 2 := by
    rw [←texActualBroadcastRunAppendMaterial T c u t,turn]
    exact texActualMovingMappedBankReplayMaterial right T (fun i=>if i=0 then 1 else 2) (fun i=>i=0)
      (by intro i hi x y; subst i; rfl) second width (fun i hi=>congrArg Configuration.state (rEarly i hi)) t ht
  have bill : paid=u+width+1 := rfl
  have atHigh : run T c (u+width)=⟨2,c.tapeA,c.tapeB,A1+Int.ofNat (width-1),c.headB⟩ := by
    rw [rightPhase width (Nat.le_refl _)]
    change embed (run (signedRulerDriveTable (b:=b) high .right .stay false) second width) 1 2=_
    rw [rEnd]
    simp [embed,second,signedRulerAddress,Motion.delta]
  have final : y=⟨3,c.tapeA,c.tapeB,A1+Int.ofNat width,c.headB⟩ := by
    change run T c paid=_
    rw [bill]
    change step T (run T c (u+width))=_
    rw [atHigh]
    have hold {q : Nat} (w : Int → Fin q) (z : Int) : overwrite w z (w z)=w := by
      funext i
      by_cases eq : i=z
      · simp [overwrite,eq]
      · simp [overwrite,eq]
    have addr : A1+(↑(width-1):Int)+1=A1+↑width := by omega
    simp [step,T,texActualSelectedBroadcastReturnToSecondSlotTableMaterial,Motion.delta,hold]
    exact addr
  refine ⟨?_,final,?_⟩
  · intro t ht
    by_cases h : t<u
    · rw [leftPhase _ h.le,lEarly _ h]
      exact (by decide : (0:Fin 4)≠3)
    · by_cases endT : t=u+width
      · rw [endT,atHigh]
        exact (by decide : (2:Fin 4)≠3)
      · have h' : t-u<width := by omega
        have ht' : t=u+(t-u) := by omega
        rw [ht',rightPhase _ h'.le,rEarly _ h']
        exact (by decide : (1:Fin 4)≠3)
  · intro t ht
    by_cases endT : t=paid
    · rw [endT]
      change ownsA y.headA ∧ ownsB y.headB
      rw [final]
      exact ⟨leaseA width widthLe,leaseB⟩
    · by_cases h : t≤u
      · rw [leftPhase _ h]
        exact lVisits t h
      · have h' : t-u≤width := by omega
        have ht' : t=u+(t-u) := by omega
        rw [ht',rightPhase _ h']
        exact rVisits _ h'

end TwoTapes.Physical.Preparation
