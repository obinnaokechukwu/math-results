module
public import WindowTexSlotNavPaintMeasuredPass
public import WindowUnaryRulerAlternation
public import WindowTexActualDetectorSelectedShortObserverFactors
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The true fixed selected allocator and its existing outer endpoint. -/
abbrev TexActualSuccessShiftA (p a : Nat) := 2*TexSelectedAllocatorFullA p a

/-- Slot 1's existing outer endpoint is independent of all old
A raw fields. Its temporary stage-cap lease excludes the final
slot sentinel. -/
def texEpochSlotOneWindowCap {p a : Nat} (w : Fin (TexActualSuccessShiftA p a)) : Bool :=
  decide (stationarySlotPayload (by decide : 0<2) w=(1:Fin 2))

def texEpochSlotOneWindowCapPut {p a : Nat} (w : Fin (TexActualSuccessShiftA p a)) (marked : Bool) :
    Fin (TexActualSuccessShiftA p a) :=
  stationarySlotWord (if marked then (1:Fin 2) else 0) (stationarySlotOld (by decide : 0<2) w)

theorem texEpochSlotOneWindowCapPutFields {p a : Nat}
    (w : Fin (TexActualSuccessShiftA p a)) (marked : Bool) :
    let y:=texEpochSlotOneWindowCapPut w marked
    texEpochSlotOneWindowCap y=marked ∧
    stationarySlotOld (by decide : 0<2) y=stationarySlotOld (by decide : 0<2) w := by
  intro y
  refine ⟨?_,stationarySlotOld_word (by decide : 0<2) _ _⟩
  unfold texEpochSlotOneWindowCap
  change decide (stationarySlotPayload (by decide : 0<2)
    (stationarySlotWord (if marked then (1:Fin 2) else 0) (stationarySlotOld (by decide : 0<2) w))=1)=_
  rw [stationarySlotPayload_word]
  cases marked <;> decide

/-- One actual reflected B short pass clears m consecutive A
temporary cap bits and advances A even on the last row. Its
B-only rewind returns to the same actual mirror high. -/
def texEpochSlotOneWindowCapClearPair {p a b : Nat}
    (highB lowB : Fin b→Bool) : Table 4 (TexActualSuccessShiftA p a) b :=
  let paint:=texSlotNavPaintPassTable (fun w _ _=>texEpochSlotOneWindowCapPut w false)
    highB lowB .left true false
  let rewind:=rulerSwapTable (signedRulerDriveTable (b:=TexActualSuccessShiftA p a) highB .right .stay false)
  phaseSpliceTable paint rewind (1:Fin 2) (0:Fin 2)

theorem texEpochActualSlotOneWindowCapClearPair {p a b : Nat}
    (highB lowB : Fin b→Bool) (c : Configuration 2 (TexActualSuccessShiftA p a) b)
    (m : Nat) (mp : 0<m) (entry : c.state=0)
    (chart : ∀ i<m,let y:=c.tapeB (signedRulerAddress c.headB .left i);
      highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i≤m,ownsA (c.headA+Int.ofNat i))
    (grant : ∀ i<m,writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (signedRulerAddress c.headB .left i)) :
    let T:=texEpochSlotOneWindowCapClearPair (p:=p) (a:=a) highB lowB
    let R:=run T (phaseSpliceOldCfg 2 c)
    let paid:=m+m
    let y:=R paid
    (∀ t<paid,(R t).state≠3) ∧ y.state=3 ∧
    y.headA=c.headA+Int.ofNat m ∧ y.headB=c.headB ∧ y.tapeB=c.tapeB ∧
    (∀ i<m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=false) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,(∀ i<m,z≠c.headA+Int.ofNat i)→y.tapeA z=c.tapeA z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro T R paid y
  let put:=fun (w : Fin (TexActualSuccessShiftA p a)) (_ _ : Bool)=>texEpochSlotOneWindowCapPut w false
  let paint:=texSlotNavPaintPassTable put highB lowB .left true false
  let mid:=run paint c m
  obtain ⟨early,mode,atA,atB,heldB,visits,ink,oldA,outside⟩:=
    texSlotNavPaintMeasuredPass put (stationarySlotOld (by decide : 0<2))
      (fun w _ _=>(texEpochSlotOneWindowCapPutFields w false).2)
      highB lowB .left true false c m mp entry chart ownsA ownsB writesA leaseA grant leaseB
  let next:=phaseSpliceView (0:Fin 2) mid
  let swapped:=rulerSwapCfg next
  let backRaw:=signedRulerDriveTable (b:=TexActualSuccessShiftA p a) highB .right .stay false
  let back:=rulerSwapTable backRaw
  have rewindAddress (i : Nat) (hi : i<m) :
      signedRulerAddress swapped.headA .right i=signedRulerAddress c.headB .left (m-1-i) := by
    change signedRulerAddress mid.headB .right i=_
    rw [atB]
    simp only [signedRulerAddress,Motion.delta,Int.one_mul,Int.neg_mul]
    change c.headB+(-((m-1:Nat):Int))+(i:Int)=c.headB+(-((m-1-i:Nat):Int))
    have sub : ((m-1-i:Nat):Int)=((m-1:Nat):Int)-(i:Int) := Int.ofNat_sub (by omega)
    rw [sub]
    omega
  have rewindChart (i : Nat) (hi : i<m) :
      highB (swapped.tapeA (signedRulerAddress swapped.headA .right i))=decide (i+1=m) := by
    rw [rewindAddress i hi]
    change highB (mid.tapeB (signedRulerAddress c.headB .left (m-1-i)))=_
    rw [heldB,(chart _ (by omega)).1]
    exact decide_eq_decide.mpr (by omega)
  have aLease (i : Nat) (hi : i<m) : ownsB (signedRulerAddress swapped.headA .right i) := by
    rw [rewindAddress i hi]
    exact leaseB _ (by omega)
  have bLease (i : Nat) (_ : i≤(if false then m else m-1)) : ownsA (signedRulerAddress swapped.headB .stay i) := by
    change ownsA (signedRulerAddress mid.headA .stay i)
    rw [atA]
    simpa [signedRulerAddress,Motion.delta] using leaseA m (Nat.le_refl _)
  obtain ⟨backEarly,backEnd,backVisits⟩:=signedRulerDriveRun highB .right .stay false swapped m mp rfl
    rewindChart ownsB ownsA aLease bLease
  have coupled (t : Nat) : run back next t=rulerSwapCfg (run backRaw swapped t) := by
    have eq : rulerSwapCfg swapped=next := rfl
    simpa only [eq] using rulerSwapRun backRaw swapped t
  have backPose : run back next m=⟨1,mid.tapeA,c.tapeB,c.headA+Int.ofNat m,c.headB⟩ := by
    rw [coupled m,backEnd]
    change (⟨1,mid.tapeA,mid.tapeB,signedRulerAddress mid.headA .stay (m-1),
      signedRulerAddress mid.headB .right (m-1)⟩ : Configuration 2 _ _)=_
    rw [atA,atB,heldB]
    simp [signedRulerAddress,Motion.delta]
  have join:=runPhaseSpliceAtFirst paint back (1:Fin 2) (0:Fin 2) c m mode
    (fun t h=>by rw [early t h]; decide)
  have final : y=phaseSpliceNewCfg 2 (run back next m) := by
    have cut:=join.2 (m-1)
    rw [show m-1+1=m by omega] at cut
    exact cut
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht bad
    by_cases first : t≤m
    · change (run (phaseSpliceTable paint back (1:Fin 2) (0:Fin 2)) (phaseSpliceOldCfg 2 c) t).state=3 at bad
      rw [join.1 t first] at bad
      have e:=congrArg Fin.val bad
      have cap:=(run paint c t).state.isLt
      change (run paint c t).state.val=3 at e
      omega
    · have h : t-m-1+1<m := by omega
      have clock : t=m+(t-m-1+1) := by omega
      change (run (phaseSpliceTable paint back (1:Fin 2) (0:Fin 2)) (phaseSpliceOldCfg 2 c) t).state=3 at bad
      rw [clock,join.2 _,coupled _,backEarly _ h] at bad
      exact (by decide : (2:Fin 4)≠3) bad
  · rw [final,backPose]; rfl
  · rw [final,backPose]; rfl
  · rw [final,backPose]; rfl
  · rw [final,backPose]; rfl
  · intro i hi
    rw [final,backPose]
    change texEpochSlotOneWindowCap (mid.tapeA (c.headA+Int.ofNat i))=false
    have h : mid.tapeA (c.headA+Int.ofNat i)=texEpochSlotOneWindowCapPut (c.tapeA (c.headA+Int.ofNat i)) false :=
      (ink i hi).2
    rw [h]
    exact (texEpochSlotOneWindowCapPutFields _ false).1
  · intro z
    rw [final,backPose]
    exact oldA z
  · intro z away
    rw [final,backPose]
    exact outside z away
  · intro t ht
    change ownsA (run (phaseSpliceTable paint back (1:Fin 2) (0:Fin 2)) (phaseSpliceOldCfg 2 c) t).headA ∧
      ownsB (run (phaseSpliceTable paint back (1:Fin 2) (0:Fin 2)) (phaseSpliceOldCfg 2 c) t).headB
    by_cases first : t≤m
    · rw [join.1 t first]
      exact visits t first
    · have h : t-m-1+1≤m := by omega
      have clock : t=m+(t-m-1+1) := by omega
      rw [clock,join.2 _,coupled _]
      exact ⟨(backVisits _ h).2,(backVisits _ h).1⟩

end TwoTapes.Physical.Preparation
