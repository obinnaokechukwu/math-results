module
public import WindowUnarySignedRulerDrive
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Literal original reflected template paint: A moves right,
B moves left, and the real short low stops both. Each paid
row sees its actual B word and performs one chosen A write.
The B word is echoed; no runtime arity or counter in control. -/
def texActualBroadcastWritePassTableMaterial {a b : Nat}
    (put : Fin a→Fin b→Fin a) (stop : Fin b→Bool) : Table 2 a b :=
  fun q x y=>if q=0 then
    ⟨if stop y then 1 else 0,put x y,y,if stop y then .stay else .right,if stop y then .stay else .left⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Actual first-hit measured reflected paint on the chosen
physical B chart. Per-paid-prefix exact writes, exterior,
and the protected observation follow from the actual row
and overwrite, not a reconstructed physical trace. -/
theorem texActualBroadcastWritePassMeasuredMaterial {a b : Nat} {α : Type}
    (put : Fin a→Fin b→Fin a) (stop : Fin b→Bool)
    (keep : Fin a→α) (held : ∀ x y,keep (put x y)=keep x)
    (c : Configuration 2 a b) (m : Nat) (mp : 0<m) (entry : c.state=0)
    (chart : ∀ i<m,stop (c.tapeB (signedRulerAddress c.headB .left i))=decide (i+1=m))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i)∧writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (signedRulerAddress c.headB .left i)) :
    let T:=texActualBroadcastWritePassTableMaterial put stop
    let R:=run T c
    let A:=fun i=>c.headA+Int.ofNat i
    let B:=signedRulerAddress c.headB .left
    let paint:=fun i=>put (c.tapeA (A i)) (c.tapeB (B i))
    ∀ t≤m, (R t).state=(if t=m then 1 else 0) ∧
      (R t).headA=A (min t (m-1)) ∧ (R t).headB=B (min t (m-1)) ∧
      (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ i<t,(R t).tapeA (A i)=paint i) ∧
      (∀ z,(∀ i<t,z≠A i)→(R t).tapeA z=c.tapeA z) ∧
      (∀ z,keep ((R t).tapeA z)=keep (c.tapeA z)) := by
  intro T R A B paint t bound
  have inject (i j : Nat) (eq : A i=A j) : i=j := by
    change c.headA+Int.ofNat i=c.headA+Int.ofNat j at eq
    simp only [Int.ofNat_eq_natCast] at eq
    omega
  have echo {d : Nat} (f : Int→Fin d) (z : Int) : overwrite f z (f z)=f := by
    funext v
    by_cases eq : v=z <;> simp [overwrite,eq]
  have plusA (i : Nat) : A i+1=A (i+1) := by
    change c.headA+Int.ofNat i+1=c.headA+Int.ofNat (i+1)
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
    omega
  have plusB (i : Nat) : B i+Motion.left.delta=B (i+1) := by
    change c.headB+(-1)*Int.ofNat i+(-1)=c.headB+(-1)*Int.ofNat (i+1)
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
    omega
  induction t with
  | zero =>
    have a0 : A 0=c.headA := Int.add_zero _
    have b0 : B 0=c.headB := by simp [B,signedRulerAddress,Motion.delta]
    refine ⟨?_,?_,?_,rfl,?_,?_,?_,fun _ _=>rfl,fun _=>rfl⟩
    · change c.state=(if 0=m then 1 else 0)
      rw [entry,ite_eq_right (Nat.ne_of_lt mp)]
    · rw [Nat.zero_min,a0]
      rfl
    · rw [Nat.zero_min,b0]
      rfl
    · change ownsA c.headA
      rw [←a0]
      exact (leaseA 0 mp).1
    · change ownsB c.headB
      rw [←b0]
      exact leaseB 0 mp
    · intro i no
      exact (Nat.not_lt_zero i no).elim
  | succ t ih =>
    have ht : t<m := by omega
    obtain ⟨state,atA,atB,heldB,_,_,ink,outside,custody⟩:=ih (by omega)
    rw [ite_eq_right (Nat.ne_of_lt ht)] at state
    have idx : min t (m-1)=t := by omega
    rw [idx] at atA atB
    have fresh : (R t).tapeA (A t)=c.tapeA (A t) :=
      outside (A t) (fun i hi eq=>Nat.ne_of_gt hi (inject t i eq))
    have rowEq : T (R t).state ((R t).tapeA (R t).headA) ((R t).tapeB (R t).headB)=
      ⟨if t+1=m then 1 else 0,paint t,c.tapeB (B t),
        if t+1=m then .stay else .right,if t+1=m then .stay else .left⟩ := by
      rw [state,atA,atB,fresh,heldB]
      have stopEq : stop (c.tapeB (B t))=decide (t+1=m) := chart t ht
      by_cases last : t+1=m
      · simp [T,texActualBroadcastWritePassTableMaterial,stopEq,last,paint]
      · simp [T,texActualBroadcastWritePassTableMaterial,stopEq,last,paint]
    have next : R (t+1)=
      ⟨if t+1=m then 1 else 0,overwrite (R t).tapeA (A t) (paint t),c.tapeB,
        A (min (t+1) (m-1)),B (min (t+1) (m-1))⟩ := by
      change step T (R t)=_
      unfold step
      dsimp only
      rw [rowEq,atA,atB,heldB,echo]
      by_cases last : t+1=m
      · have eq : m-1=t := by omega
        simp only [ite_eq_left last]
        rw [eq,Nat.min_eq_right (Nat.le_succ _)]
        change (⟨1,overwrite (R t).tapeA (A t) (paint t),c.tapeB,A t+0,B t+0⟩ : Configuration 2 a b)=_
        rw [Int.add_zero,Int.add_zero]
      · simp only [ite_eq_right last]
        rw [Nat.min_eq_left (by omega : t+1≤m-1)]
        change (⟨0,overwrite (R t).tapeA (A t) (paint t),c.tapeB,A t+1,B t+Motion.left.delta⟩ : Configuration 2 a b)=_
        rw [plusA,plusB]
    rw [next]
    have inside : min (t+1) (m-1)<m := (Nat.min_le_right _ _).trans_lt (Nat.sub_lt mp (by decide))
    refine ⟨rfl,rfl,rfl,rfl,(leaseA _ inside).1,leaseB _ inside,?_,?_,?_⟩
    · intro i hi
      change overwrite (R t).tapeA (A t) (paint t) (A i)=paint i
      by_cases now : i=t
      · subst i
        rw [overwrite,ite_eq_left rfl]
      · have away : A i≠A t := fun h=>now (inject i t h)
        rw [overwrite,ite_eq_right away]
        exact ink i (by omega)
    · intro z away
      change overwrite (R t).tapeA (A t) (paint t) z=c.tapeA z
      rw [overwrite,ite_eq_right (away t (by omega))]
      exact outside z (fun i hi=>away i (by omega))
    · intro z
      change keep (overwrite (R t).tapeA (A t) (paint t) z)=keep (c.tapeA z)
      by_cases here : z=A t
      · rw [here,overwrite,ite_eq_left rfl]
        exact held _ _
      · rw [overwrite,ite_eq_right here]
        exact custody z

end TwoTapes.Physical.Preparation
