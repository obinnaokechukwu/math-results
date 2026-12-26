module
public import WindowTexOriginalActualDetectorFieldPrimitiveCore
public import WindowTexOriginalSharedRecordPut
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Save the actually prepared incoming A strip on its own disjoint
B band. The selected local data tuple's Bool stores validity
here, not a virtual head mark. Every m-cell destination is
freshly written; unused prefix positions receive the fixed
filler and false. Other logical lanes and original raw control
fields are unchanged. -/
def texOriginalSaveIncomingLaneTable {p b a k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (lane : Fin k)
    (incoming : Fin a→Fin g) (valid lastA : Fin a→Bool) (filler : Fin g) :
    Table 2 a (TexOriginalSharedFrameB p b) :=
  fun q x y =>
    if q=0 then
      let body := unitRulerOld hd (unitRulerOld hh (unitRulerOld hr y))
      let dst := texOriginalWriteRetainedTrack E lane
        (if valid x then incoming x else filler,valid x) (stationaryTaggedSlotData hp body)
      let word := texOriginalSharedRecordPut hp hd hh hr y dst (stationaryTaggedSlotLast body)
      ⟨if lastA x then 1 else 0,x,word,if lastA x then .stay else .right,
        if lastA x then .stay else .right⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalSaveIncomingLaneMeasured
    {p b a k g : Nat} (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (lane : Fin k)
    (incoming : Fin a→Fin g) (valid lastA : Fin a→Bool) (filler : Fin g)
    (n : Nat) (pos : 0<n)
    (seed : Configuration 2 a (TexOriginalSharedFrameB p b)) (start : seed.state=0)
    (source : ∀ i<n,lastA (seed.tapeA (seed.headA+Int.ofNat i))=decide (i+1=n))
    (ownsA ownsB writesB : Int → Prop)
    (leaseA : ∀ i<n,ownsA (seed.headA+Int.ofNat i))
    (leaseB : ∀ i<n,ownsB ((seed.headB+Int.ofNat i)) ∧ writesB ((seed.headB+Int.ofNat i))) :
    let T := texOriginalSaveIncomingLaneTable hp hd hh hr E lane incoming valid lastA filler
    let R := run T seed
    let A := fun i => seed.headA+Int.ofNat i
    let B := fun i=>seed.headB+Int.ofNat i
    let write := fun i =>
      let x := seed.tapeA (A i)
      let y := seed.tapeB (B i)
      let body := unitRulerOld hd (unitRulerOld hh (unitRulerOld hr y))
      let dst := texOriginalWriteRetainedTrack E lane (if valid x then incoming x else filler,valid x)
        (stationaryTaggedSlotData hp body)
      texOriginalSharedRecordPut hp hd hh hr y dst (stationaryTaggedSlotLast body)
    (∀ t≤n, (R t).state=(if t=n then 1 else 0) ∧
      (R t).headA=A (min t (n-1)) ∧ (R t).headB=B (min t (n-1)) ∧
      (R t).tapeA=seed.tapeA ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ i<t,(R t).tapeB (B i)=write i) ∧
      (∀ z,(∀ i<t,z≠B i) → (R t).tapeB z=seed.tapeB z)) := by
  intro T R A B write t cap
  have signedInject (i j : Nat) (h : B i=B j) : i=j := by
    change seed.headB+(i:Int)=seed.headB+(j:Int) at h
    omega
  have stepB (i : Nat) : B i+1=B (i+1) := by
    change seed.headB+(i:Int)+1=seed.headB+((i+1:Nat):Int)
    omega
  have echo {m : Nat} (f : Int → Fin m) (z : Int) : overwrite f z (f z)=f := by
    funext j
    by_cases eq : j=z <;> simp [overwrite,eq]
  induction t with
  | zero =>
    have b0 : B 0=seed.headB := by
      exact Int.add_zero _
    have a0 : A 0=seed.headA := Int.add_zero _
    refine ⟨?_,?_,?_,rfl,?_,?_,?_,fun _ _ => rfl⟩
    · change seed.state=(if 0=n then 1 else 0)
      rw [start,ite_eq_right (Nat.ne_of_lt pos)]
    · rw [Nat.zero_min,a0]
      rfl
    · rw [Nat.zero_min,b0]
      rfl
    · change ownsA seed.headA
      rw [←a0]
      exact leaseA 0 pos
    · change ownsB seed.headB
      rw [←b0]
      exact (leaseB 0 pos).1
    · intro i no
      exact (Nat.not_lt_zero i no).elim
  | succ t ih =>
    have h : t<n := by omega
    obtain ⟨state,ha,hb,held,_,_,wrote,outside⟩ := ih (by omega)
    rw [ite_eq_right (Nat.ne_of_lt h)] at state
    have idx : min t (n-1)=t := by omega
    rw [idx] at ha hb
    have old : (R t).tapeB (B t)=seed.tapeB (B t) :=
      outside (B t) (fun i earlier eq => (Nat.ne_of_gt earlier) (signedInject t i eq))
    have nextRow : T (R t).state ((R t).tapeA (R t).headA) ((R t).tapeB (R t).headB)=
        ⟨if t+1=n then 1 else 0,seed.tapeA (A t),write t,
          if t+1=n then .stay else .right,if t+1=n then .stay else .right⟩ := by
      rw [state,ha,hb,held,old]
      have seen : lastA (seed.tapeA (A t))=decide (t+1=n) := source t h
      by_cases stop : t+1=n
      · simp [T,texOriginalSaveIncomingLaneTable,seen,stop,write]
      · simp [T,texOriginalSaveIncomingLaneTable,seen,stop,write]
    have next : R (t+1)=
        ⟨if t+1=n then 1 else 0,seed.tapeA,overwrite (R t).tapeB (B t) (write t),
          A (min (t+1) (n-1)),B (min (t+1) (n-1))⟩ := by
      change step T (R t)=_
      unfold step
      dsimp only
      rw [nextRow,ha,hb,held,echo]
      by_cases last : t+1=n
      · have eq : n-1=t := by omega
        rw [ite_eq_left last,ite_eq_left last,eq,Nat.min_eq_right (Nat.le_succ _)]
        change (⟨1,seed.tapeA,overwrite (R t).tapeB (B t) (write t),A t+0,B t+0⟩ :
          Configuration 2 a (TexOriginalSharedFrameB p b))=_
        rw [Int.add_zero,Int.add_zero]
      · have lhs : A t+1=A (t+1) := by
          change seed.headA+(t:Int)+1=seed.headA+((t+1:Nat):Int)
          omega
        rw [ite_eq_right last,ite_eq_right last,Nat.min_eq_left (by omega : t+1≤n-1)]
        change (⟨0,seed.tapeA,overwrite (R t).tapeB (B t) (write t),A t+1,B t+1⟩ :
          Configuration 2 a (TexOriginalSharedFrameB p b))=_
        rw [lhs,stepB]
    rw [next]
    have within : min (t+1) (n-1)<n := (Nat.min_le_right _ _).trans_lt (Nat.sub_lt pos (by decide))
    refine ⟨rfl,rfl,rfl,rfl,leaseA _ within,(leaseB _ within).1,?_,?_⟩
    · intro i cap
      change overwrite (R t).tapeB (B t) (write t) (B i)=write i
      by_cases now : i=t
      · subst i
        simp [overwrite]
      · have notHere : B i≠B t := fun h => now (signedInject i t h)
        rw [show overwrite (R t).tapeB (B t) (write t) (B i)=(R t).tapeB (B i) by simp [overwrite,notHere]]
        exact wrote i (by omega)
    · intro z disjoint
      change overwrite (R t).tapeB (B t) (write t) z=seed.tapeB z
      have h : z≠B t := disjoint t (by omega)
      rw [show overwrite (R t).tapeB (B t) (write t) z=(R t).tapeB z by simp [overwrite,h]]
      exact outside z (fun i prior => disjoint i (by omega))

end TwoTapes.Physical.Preparation
