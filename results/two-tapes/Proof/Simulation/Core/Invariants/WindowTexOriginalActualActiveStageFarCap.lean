module
public import WindowTexActualEpochSlotOneWindowCapClearPairs
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texEpochSlotOneFinalWindowCapTable {p a b : Nat} : Table 2 (TexActualSuccessShiftA p a) b :=
  fun q x y=>if q=0 then ⟨1,texEpochSlotOneWindowCapPut x true,y,.stay,.stay⟩
    else ⟨q,x,y,.stay,.stay⟩


/-- Actual cap author restricted to the active slot stage, not A1.
The original six physically reflected short-ruler paint pairs
clear exactly the first 6m cells, then one real cap stamp at the
inclusive far cell. It leaves A at far so a separate real current
slot-low return can locate stage-left, without relying on a stale
origin at that interior address. -/
theorem texOriginalActualActiveStageFarCap {p a b : Nat}
    (highB lowB : Fin b→Bool) (c : Configuration 2 (TexActualSuccessShiftA p a) b)
    (m : Nat) (mp : 0<m) (entry : c.state=0)
    (chart : ∀ i<m,let y:=c.tapeB (signedRulerAddress c.headB .left i);
      highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i≤6*m,ownsA (c.headA+Int.ofNat i))
    (grant : ∀ i≤6*m,writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (signedRulerAddress c.headB .left i)) :
    let clear := texEpochSlotOneWindowCapClearPairs (p:=p) (a:=a) highB lowB 5
    let mark := texEpochSlotOneFinalWindowCapTable (p:=p) (a:=a) (b:=b)
    let T := phaseSpliceTable clear mark (23:Fin 24) (0:Fin 2)
    let seed := phaseSpliceOldCfg 2 (texFixedForwardPairSeed 5 c)
    let R := run T seed
    let paid := 6*(m+m)+1
    let y := R paid
    (∀ t<paid,(R t).state≠25) ∧ y.state=25 ∧
    y.headA=c.headA+Int.ofNat (6*m) ∧ y.headB=c.headB ∧ y.tapeB=c.tapeB ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=decide (i=6*m)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,(∀ i≤6*m,z≠c.headA+Int.ofNat i)→y.tapeA z=c.tapeA z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro clearTable markTable T seed R paid y
  let clear:=texEpochSlotOneWindowCapClearPairs (p:=p) (a:=a) highB lowB 5
  let clearSeed:=texFixedForwardPairSeed 5 c
  let firstPaid:=6*(m+m)
  let v:=run clear clearSeed firstPaid
  obtain ⟨early,mode,atA,atB,heldB,caps,oldA,outside,visits⟩:=
    texEpochActualSlotOneWindowCapClearPairs highB lowB 5 c m mp entry chart ownsA ownsB writesA
      leaseA (fun i hi=>grant i hi.le) leaseB
  let mark:=texEpochSlotOneFinalWindowCapTable (p:=p) (a:=a) (b:=b)
  let markSeed:=phaseSpliceView (0:Fin 2) v
  let finalA:=c.headA+Int.ofNat (6*m)
  let out:=texEpochSlotOneWindowCapPut (v.tapeA finalA) true
  have echo {q : Nat} (w : Int→Fin q) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases same : i=z <;> simp [overwrite,same]
  have markPose : run mark markSeed 1=⟨1,overwrite v.tapeA finalA out,c.tapeB,finalA,c.headB⟩ := by
    change step mark markSeed=_
    unfold step mark texEpochSlotOneFinalWindowCapTable
    dsimp [markSeed,phaseSpliceView]
    have va : v.headA=finalA := atA
    have vb : v.headB=c.headB := atB
    have vt : v.tapeB=c.tapeB := heldB
    rw [echo,va,vb,vt]
    simp [out,Motion.delta]
  let author:=phaseSpliceTable clear mark (23:Fin 24) (0:Fin 2)
  let authorSeed:=phaseSpliceOldCfg 2 clearSeed
  let authorPaid:=firstPaid+1
  let mid:=run author authorSeed authorPaid
  have join:=runPhaseSpliceAtFirst clear mark (23:Fin 24) (0:Fin 2)
    clearSeed firstPaid mode early
  have authorPose : mid=⟨25,overwrite v.tapeA finalA out,c.tapeB,finalA,c.headB⟩ := by
    change run author authorSeed (firstPaid+1)=_
    rw [join.2 0,markPose]
    rfl
  have authorEarly (t : Nat) (ht : t<authorPaid) : (run author authorSeed t).state≠25 := by
    have h : t≤firstPaid := by omega
    rw [join.1 t h]
    intro bad
    have e:=congrArg Fin.val bad
    have cap:=(run clear clearSeed t).state.isLt
    change (run clear clearSeed t).state.val=25 at e
    omega
  have authorOwn (t : Nat) (ht : t≤authorPaid) :
      ownsA (run author authorSeed t).headA ∧ ownsB (run author authorSeed t).headB := by
    by_cases first : t≤firstPaid
    · rw [join.1 t first]
      exact visits t first
    · have eq : t=authorPaid := by omega
      rw [eq]
      change ownsA mid.headA ∧ ownsB mid.headB
      rw [authorPose]
      exact ⟨leaseA _ (Nat.le_refl _),by simpa [signedRulerAddress] using leaseB 0 mp⟩
  have allCaps (i : Nat) (hi : i≤6*m) :
      texEpochSlotOneWindowCap (mid.tapeA (c.headA+Int.ofNat i))=decide (i=6*m) := by
    rw [authorPose]
    by_cases same : i=6*m
    · subst i
      change texEpochSlotOneWindowCap (overwrite v.tapeA finalA out finalA)=_
      rw [overwrite,ite_eq_left rfl]
      simpa using (texEpochSlotOneWindowCapPutFields (v.tapeA finalA) true).1
    · have away : c.headA+Int.ofNat i≠finalA := by
        change c.headA+(i:Int)≠c.headA+((6*m:Nat):Int)
        omega
      change texEpochSlotOneWindowCap (overwrite v.tapeA finalA out (c.headA+Int.ofNat i))=_
      rw [overwrite,ite_eq_right away]
      exact (caps i (by omega)).trans (decide_eq_false same).symm
  have allRaw (z : Int) :
      stationarySlotOld (by decide : 0<2) (mid.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z) := by
    rw [authorPose]
    change stationarySlotOld (by decide : 0<2) (overwrite v.tapeA finalA out z)=_
    by_cases same : z=finalA
    · rw [same,overwrite,ite_eq_left rfl]
      exact (texEpochSlotOneWindowCapPutFields _ true).2.trans (oldA finalA)
    · rw [overwrite,ite_eq_right same]
      exact oldA z
  have allOuter (z : Int) (away : ∀ i≤6*m,z≠c.headA+Int.ofNat i) : mid.tapeA z=c.tapeA z := by
    rw [authorPose]
    change overwrite v.tapeA finalA out z=c.tapeA z
    rw [overwrite,ite_eq_right (away _ (Nat.le_refl _))]
    exact outside z (fun i hi=>away i hi.le)

  refine ⟨authorEarly,?_,?_,?_,?_,allCaps,allRaw,allOuter,authorOwn⟩
  · change mid.state=25
    rw [authorPose]
  · change mid.headA=_
    rw [authorPose]
  · change mid.headB=_
    rw [authorPose]
  · change mid.tapeB=_
    rw [authorPose]

end TwoTapes.Physical.Preparation
