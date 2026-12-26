module
public import WindowTexActualMovingReturnedWholePutMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- True physical returned readback of all 4m+1 increasing
columns. Only each actually visited A payload and B lane guide
is written; both actual old field families and exterior survive. -/
theorem texActualMovingReturnedReadbackMeasuredMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (m : Nat)
    (cap : ∀ i≤4*m,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i=4*m then (1:Fin 2) else 0))
    (ownsA ownsB writesA : Int → Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤4*m,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualMovingReturnedReadbackTableMaterial hp hd hh hr hg D
    let R:=run T c
    let n:=4*m+1
    let y:=R n
    (∀ t<n,(R t).state=0) ∧ y.state=1 ∧ y.headA=c.headA+Int.ofNat (4*m) ∧ y.headB=c.headB+Int.ofNat (4*m) ∧
    (∀ i≤4*m,∀ j,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) j=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i))) j) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ z,(∀ i≤4*m,z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z) ∧
    (∀ t≤n,∀ z,stationarySlotOld (texEpochRecordGuidePos hg) ((R t).tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ i≤4*m,∀ j,texEpochLaneGuideRead D hg (y.tapeB (c.headB+Int.ofNat i)) j=false) ∧
    (∀ t≤n,∀ z,texEpochRecordLeftRead hg ((R t).tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ t≤n,∀ z,(∀ i<t,z≠c.headB+Int.ofNat i) → (R t).tapeB z=c.tapeB z) ∧
    (∀ t≤n,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤n,(R t).headA=c.headA+Int.ofNat (min t (4*m)) ∧ (R t).headB=c.headB+Int.ofNat (min t (4*m))) := by
  intro T R n y
  let A:=fun i=>c.headA+Int.ofNat i
  let B:=fun i=>c.headB+Int.ofNat i
  let row:=fun i=>T 0 (c.tapeA (A i)) (c.tapeB (B i))
  have rowFields (i:Nat):=
    texActualMovingReturnedReadbackActiveRowFieldsMaterial hp hd hh hr hg D E (c.tapeA (A i)) (c.tapeB (B i))
  have all (t:Nat) (ht:t≤n) :
      (R t).state=(if t=n then 1 else 0) ∧
      (R t).headA=A (min t (4*m)) ∧ (R t).headB=B (min t (4*m)) ∧
      (∀ i<t,(R t).tapeA (A i)=(row i).writeA) ∧
      (∀ i<t,(R t).tapeB (B i)=(row i).writeB) ∧
      (∀ z,(∀ i<t,z≠A i) → (R t).tapeA z=c.tapeA z) ∧
      (∀ z,(∀ i<t,z≠B i) → (R t).tapeB z=c.tapeB z) := by
    induction t with
    | zero =>
      have no:(0:Nat)≠n:=by dsimp [n]; omega
      refine ⟨?_,?_,?_,?_,?_,fun _ _=>rfl,fun _ _=>rfl⟩
      · rw [ite_eq_right no]; change c.state=0; exact entry
      · change c.headA=c.headA+0; rw [Int.add_zero]
      · change c.headB=c.headB+0; rw [Int.add_zero]
      · intro i hi; omega
      · intro i hi; omega
    | succ t ih =>
      have lt:t<n:=by omega
      have le:t≤4*m:=by dsimp [n] at lt; omega
      obtain ⟨mode,headA,headB,copyA,copyB,offA,offB⟩:=ih lt.le
      rw [ite_eq_right (Nat.ne_of_lt lt)] at mode
      rw [Nat.min_eq_left le] at headA headB
      have injA (i j:Nat) (eq:A i=A j):i=j:=by
        change c.headA+Int.ofNat i=c.headA+Int.ofNat j at eq
        exact Int.ofNat_inj.mp (Int.add_left_cancel eq)
      have injB (i j:Nat) (eq:B i=B j):i=j:=by
        change c.headB+Int.ofNat i=c.headB+Int.ofNat j at eq
        exact Int.ofNat_inj.mp (Int.add_left_cancel eq)
      have freshA:(R t).tapeA (A t)=c.tapeA (A t):=offA _ (fun i hi eq=>Nat.ne_of_lt hi (injA _ _ eq.symm))
      have freshB:(R t).tapeB (B t)=c.tapeB (B t):=offB _ (fun i hi eq=>Nat.ne_of_lt hi (injB _ _ eq.symm))
      have _grant:writesA (R t).headA:=by rw [headA]; exact (leaseA t le).2
      have marker:texEpochSlotOneWindowCap (c.tapeA (A t))=decide (t+1=n):=by
        unfold texEpochSlotOneWindowCap
        change decide (stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat t))=1)=_
        rw [cap t le]
        by_cases last:t=4*m
        · have endTime:t+1=n:=by dsimp [n]; omega
          rw [ite_eq_left last]
          exact (decide_eq_true_eq.mpr endTime).symm
        · have endTime:t+1≠n:=by dsimp [n]; omega
          rw [ite_eq_right last]
          exact (decide_eq_false_iff_not.mpr endTime).symm
      have rows : row t=⟨if t+1=n then 1 else 0,(row t).writeA,(row t).writeB,
          if t+1=n then .stay else .right,if t+1=n then .stay else .right⟩:=by
        change T 0 (c.tapeA (A t)) (c.tapeB (B t))=_
        unfold T texActualMovingReturnedReadbackTableMaterial
        simp only [marker,decide_eq_true_eq]
        rfl
      have currentRow : T (R t).state ((R t).tapeA (R t).headA) ((R t).tapeB (R t).headB)=row t:=by
        rw [mode,headA,headB,freshA,freshB]
      have next:R (t+1)=⟨if t+1=n then 1 else 0,
          overwrite (R t).tapeA (A t) (row t).writeA,
          overwrite (R t).tapeB (B t) (row t).writeB,
          A (min (t+1) (4*m)),B (min (t+1) (4*m))⟩:=by
        change step T (R t)=_
        unfold step
        rw [currentRow]
        have control:(row t).state=if t+1=n then 1 else 0:=congrArg Instruction.state rows
        have motionA:(row t).moveA=if t+1=n then .stay else .right:=congrArg Instruction.moveA rows
        have motionB:(row t).moveB=if t+1=n then .stay else .right:=congrArg Instruction.moveB rows
        dsimp only
        rw [control,motionA,motionB,headA,headB]
        by_cases last:t+1=n
        · have eq:t=4*m:=by dsimp [n] at last; omega
          simp only [ite_eq_left last,Motion.delta,Int.add_zero]
          rw [eq,Nat.min_eq_right (by omega)]
        · have capNext:t+1≤4*m:=by dsimp [n] at *; omega
          simp only [ite_eq_right last,Motion.delta,Nat.min_eq_left capNext]
          simp [A,B,Int.add_assoc]
      rw [next]
      refine ⟨rfl,rfl,rfl,?_,?_,?_,?_⟩
      · intro i hi
        change overwrite (R t).tapeA (A t) (row t).writeA (A i)=(row i).writeA
        by_cases eq:i=t
        · subst i; exact ite_eq_left rfl
        · rw [overwrite,ite_eq_right (fun h=>eq (injA _ _ h))]
          exact copyA i (by omega)
      · intro i hi
        change overwrite (R t).tapeB (B t) (row t).writeB (B i)=(row i).writeB
        by_cases eq:i=t
        · subst i; exact ite_eq_left rfl
        · rw [overwrite,ite_eq_right (fun h=>eq (injB _ _ h))]
          exact copyB i (by omega)
      · intro z away
        change overwrite (R t).tapeA (A t) (row t).writeA z=c.tapeA z
        rw [overwrite,ite_eq_right (away t (Nat.lt_succ_self _))]
        exact offA z (fun i hi=>away i (by omega))
      · intro z away
        change overwrite (R t).tapeB (B t) (row t).writeB z=c.tapeB z
        rw [overwrite,ite_eq_right (away t (Nat.lt_succ_self _))]
        exact offB z (fun i hi=>away i (by omega))
  have final:=all n le_rfl
  have capMin:min n (4*m)=4*m:=Nat.min_eq_right (by dsimp [n]; omega)
  have lastA (i:Nat) (hi:i≤4*m):y.tapeA (A i)=(row i).writeA:=final.2.2.2.1 i (by dsimp [n]; omega)
  have lastB (i:Nat) (hi:i≤4*m):y.tapeB (B i)=(row i).writeB:=final.2.2.2.2.1 i (by dsimp [n]; omega)
  have Bfields (t:Nat)(ht:t≤n)(z:Int):
      stationarySlotOld (texEpochRecordGuidePos hg) ((R t).tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
      texEpochRecordLeftRead hg ((R t).tapeB z)=texEpochRecordLeftRead hg (c.tapeB z):=by
    classical
    have f:=all t ht
    by_cases inside:∃ i<t,z=B i
    · obtain ⟨i,hi,rfl⟩:=inside
      rw [f.2.2.2.2.1 i hi]
      exact ⟨(rowFields i).2.2.1,(rowFields i).2.2.2.1⟩
    · rw [f.2.2.2.2.2.2 z (fun i hi eq=>inside ⟨i,hi,eq⟩)]
      exact ⟨rfl,rfl⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht; exact (all t ht.le).1.trans (ite_eq_right (Nat.ne_of_lt ht))
  · exact final.1.trans (ite_eq_left rfl)
  · exact final.2.1.trans (congrArg A capMin)
  · exact final.2.2.1.trans (congrArg B capMin)
  · intro i hi j
    change texEpochIncomingSlotDatum hp E (y.tapeA (A i)) j=_
    rw [lastA i hi]
    exact (rowFields i).1 j
  · intro z
    classical
    by_cases inside:∃ i≤4*m,z=A i
    · obtain ⟨i,hi,rfl⟩:=inside
      rw [lastA i hi]
      exact (rowFields i).2.1
    · rw [final.2.2.2.2.2.1 z (fun i hi eq=>inside ⟨i,by dsimp [n] at hi; omega,eq⟩)]
  · intro z away; exact final.2.2.2.2.2.1 z (fun i hi=>away i (by dsimp [n] at hi; omega))
  · intro t ht z; exact (Bfields t ht z).1
  · intro i hi j
    change texEpochLaneGuideRead D hg (y.tapeB (B i)) j=false
    rw [lastB i hi]
    exact (rowFields i).2.2.2.2 j
  · intro t ht z; exact (Bfields t ht z).2
  · intro t ht z; exact (all t ht).2.2.2.2.2.2 z
  · intro t ht
    have f:=all t ht
    rw [f.2.1,f.2.2.1]
    exact ⟨(leaseA _ (Nat.min_le_right _ _)).1,leaseB _ (Nat.min_le_right _ _)⟩
  · intro t ht
    have f:=all t ht
    exact ⟨f.2.1,f.2.2.1⟩

end TwoTapes.Physical.Preparation
