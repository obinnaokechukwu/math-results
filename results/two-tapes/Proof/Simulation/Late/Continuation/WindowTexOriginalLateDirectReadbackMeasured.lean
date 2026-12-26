module
public import WindowTexOriginalDirectEndpointReservedA
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Late direct return stages the whole aligned child record into
the leased A slot. The authentic independently authored A endpoint
controls the row, never a child scratch endpoint. -/
def texOriginalLateDirectReadbackTable {p b h : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) :
    Table 2 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b) :=
  fun q x y =>
    if q=0 then
      let raw := texOriginalDirectEndpointOld x
      let edge := texOriginalDirectEndpointBit x
      let word := stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr y)))
      let w := stationarySlotWord edge (stationaryTaggedSlotPut hp raw word (stationaryTaggedSlotLast raw))
      ⟨if edge=1 then 1 else 0,w,y,if edge=1 then .stay else .right,if edge=1 then .stay else .right⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Physical readback on n actual reached child record cells at C.
No scope for inspecting unrelated child words is granted. -/
theorem texOriginalLateDirectReadbackMeasured {p b h : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (n : Nat) (pos : 0<n)
    (c : Configuration 2 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b)) (start : c.state=0)
    (last : ∀ i<n,texOriginalDirectEndpointBit (c.tapeA (c.headA+Int.ofNat i))=
      (if i+1=n then (1 : Fin 2) else 0))
    (ownsA ownsB writeA : Int → Prop)
    (leaseA : ∀ i<n,ownsA (c.headA+Int.ofNat i) ∧ writeA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<n,ownsB (c.headB+Int.ofNat i)) :
    let T := texOriginalLateDirectReadbackTable hp hd hh hr
    let R := run T c
    let A := fun i : Nat=>c.headA+Int.ofNat i
    let B := fun i : Nat=>c.headB+Int.ofNat i
    let stage := fun i : Nat=>
      let x := c.tapeA (A i)
      let raw := texOriginalDirectEndpointOld x
      let y := c.tapeB (B i)
      let word := stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr y)))
      stationarySlotWord (texOriginalDirectEndpointBit x) (stationaryTaggedSlotPut hp raw word (stationaryTaggedSlotLast raw))
    ∀ t≤n,(R t).state=(if t=n then 1 else 0) ∧
      (R t).headA=A (min t (n-1)) ∧ (R t).headB=B (min t (n-1)) ∧
      (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ i<t,(R t).tapeA (A i)=stage i) ∧
      (∀ z,(∀ i<t,z≠A i) → (R t).tapeA z=c.tapeA z) := by
  intro T R A B stage t cap
  have inject (i j : Nat) (eq : A i=A j) : i=j := by
    change c.headA+Int.ofNat i=c.headA+Int.ofNat j at eq
    exact Int.ofNat_inj.mp (Int.add_left_cancel eq)
  have echo {b₀ : Nat} (f : Int → Fin b₀) (z : Int) : overwrite f z (f z)=f := by
    funext i
    by_cases same : i=z <;> simp [overwrite,same]
  induction t with
  | zero =>
    have a0 : A 0=c.headA := Int.add_zero _
    have b0 : B 0=c.headB := Int.add_zero _
    refine ⟨?_,?_,?_,rfl,?_,?_,?_,fun _ _=>rfl⟩
    · change c.state=_
      rw [start,ite_eq_right (Nat.ne_of_lt pos)]
    · rw [Nat.zero_min,a0]
      rfl
    · rw [Nat.zero_min,b0]
      rfl
    · change ownsA c.headA
      rw [←a0]
      exact (leaseA 0 pos).1
    · change ownsB c.headB
      rw [←b0]
      exact leaseB 0 pos
    · intro i impossible
      exact (Nat.not_lt_zero _ impossible).elim
  | succ t ih =>
    have ht : t<n := by omega
    obtain ⟨live,ha,hb,bHeld,_,_,wrote,outside⟩ := ih (Nat.le_of_lt ht)
    rw [ite_eq_right (Nat.ne_of_lt ht)] at live
    have idx : min t (n-1)=t := by omega
    rw [idx] at ha hb
    have unwritten : (R t).tapeA (A t)=c.tapeA (A t) :=
      outside _ (fun i lt eq=>(Nat.ne_of_gt lt) (inject t i eq))
    have row :
        T (R t).state ((R t).tapeA (R t).headA) ((R t).tapeB (R t).headB)=
        ⟨if t+1=n then 1 else 0,stage t,c.tapeB (B t),
          if t+1=n then .stay else .right,if t+1=n then .stay else .right⟩ := by
      rw [live,ha,hb,unwritten,bHeld]
      have edge : texOriginalDirectEndpointBit (c.tapeA (A t))=(if t+1=n then (1:Fin 2) else 0) := last t ht
      by_cases stop : t+1=n <;>
        simp [T,texOriginalLateDirectReadbackTable,edge,stop,stage]
    have next : R (t+1)=
        ⟨if t+1=n then 1 else 0,overwrite (R t).tapeA (A t) (stage t),c.tapeB,
          A (min (t+1) (n-1)),B (min (t+1) (n-1))⟩ := by
      change step T (R t)=_
      unfold step
      dsimp only
      rw [row,ha,hb,bHeld,echo]
      by_cases stop : t+1=n
      · have eq : min (t+1) (n-1)=t := by omega
        rw [ite_eq_left stop,ite_eq_left stop,eq]
        change (⟨1,overwrite (R t).tapeA (A t) (stage t),c.tapeB,A t+0,B t+0⟩ :
          Configuration 2 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b))=_
        rw [Int.add_zero,Int.add_zero]
      · have eq : min (t+1) (n-1)=t+1 := by omega
        have aN : A t+1=A (t+1) := by
          dsimp only [A]
          rw [Int.add_assoc]
          exact congrArg (fun z=>c.headA+z) (Int.ofNat_add_ofNat t 1)
        have bN : B t+1=B (t+1) := by
          dsimp only [B]
          rw [Int.add_assoc]
          exact congrArg (fun z=>c.headB+z) (Int.ofNat_add_ofNat t 1)
        rw [ite_eq_right stop,ite_eq_right stop,eq]
        change (⟨0,overwrite (R t).tapeA (A t) (stage t),c.tapeB,A t+1,B t+1⟩ :
          Configuration 2 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b))=_
        rw [aN,bN]
    rw [next]
    have within : min (t+1) (n-1)<n := by omega
    refine ⟨rfl,rfl,rfl,rfl,(leaseA _ within).1,leaseB _ within,?_,?_⟩
    · intro i hi
      change overwrite (R t).tapeA (A t) (stage t) (A i)=stage i
      by_cases eq : i=t
      · subst i
        simp [overwrite]
      · rw [overwrite,ite_eq_right (fun eqA=>eq (inject i t eqA))]
        exact wrote _ (by omega)
    · intro z off
      change overwrite (R t).tapeA (A t) (stage t) z=c.tapeA z
      rw [overwrite,ite_eq_right (off t (by omega))]
      exact outside z (fun i hi=>off i (by omega))

end TwoTapes.Physical.Preparation
