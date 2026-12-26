module
public import WindowTexOriginalWindowCopybackActualLaneFields
public import WindowTexActualEpochIncomingSlotLens
public import WindowTexWindowTemplateAdvance
public import WindowTexActualEpochLaneGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real signed stationary-to-one-slot assignment on the exact
common physical A/B carrier. The actual template's valid prefRead
alone moves B; unused positions are physically scrubbed and do
not advance B. Even the last valid cell performs its one paid
B move, so consecutive assigned strips meet without overlap. -/
def texEpochAssignIncomingLaneTable {p h b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (gr : 0<r)
    (prefRead cap : Fin (2*TexOriginalDirectDonorA p h)→Bool) (filler : Fin g) (reverse : Bool) :
    Table 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*(TexOriginalSharedFrameB p b)) :=
  fun q x y =>
    if q=0 then
      let v : Fin g×Bool :=
        if prefRead x then
          ((texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos gr) y) lane).1,true)
        else (filler,false)
      ⟨if cap x then 1 else 0,texEpochIncomingSlotPut hp E lane x v,y,
        if cap x then .stay else .right,
        if prefRead x then texWindowTemplateBMotion reverse else .stay⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- All m actual paid assignment rows on a reached slot and a
true signed stationary source. When used=0 the entire selected
scratch lane is scrubbed but the B head does not move. Real
landing ownership covers the one-past last incoming symbol. -/
theorem texEpochAssignIncomingLaneMeasured {p h b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (gr : 0<r)
    (prefRead cap : Fin (2*TexOriginalDirectDonorA p h)→Bool) (filler : Fin g) (reverse : Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*(TexOriginalSharedFrameB p b)))
    (m used : Nat) (mp : 0<m) (_fit : used≤m) (entry : c.state=0)
    (template : ∀ i<m,let x:=c.tapeA (c.headA+Int.ofNat i)
      prefRead x=decide (i<used) ∧ cap x=decide (i+1=m))
    (ownsA ownsB writeA : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i) ∧ writeA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤used,ownsB (texWindowTemplateBAddress reverse c.headB i)) :
    let T := texEpochAssignIncomingLaneTable hp hd hh hr E lane gr prefRead cap filler reverse
    let R := run T c
    let A := fun i=>c.headA+Int.ofNat i
    let B := texWindowTemplateBAddress reverse c.headB
    let value := fun i=>if i<used then
      ((texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld (texEpochRecordGuidePos gr) (c.tapeB (B i))) lane).1,true)
      else (filler,false)
    (∀ t≤m,(R t).state=(if t=m then 1 else 0) ∧
      (R t).headA=A (min t (m-1)) ∧ (R t).headB=B (min t used) ∧
      (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ i<t,(R t).tapeA (A i)=texEpochIncomingSlotPut hp E lane (c.tapeA (A i)) (value i)) ∧
      (∀ z,(∀ i<t,z≠A i) → (R t).tapeA z=c.tapeA z)) ∧
    (∀ i<m,texEpochIncomingSlotDatum hp E ((R m).tapeA (A i)) lane=value i) ∧
    (∀ t≤m,∀ z,texEpochIncomingSlotProtected hp ((R t).tapeA z)=
      texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ t≤m,∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E ((R t).tapeA z) j=
      texEpochIncomingSlotDatum hp E (c.tapeA z) j) := by
  intro T R A B value
  have inject (i j : Nat) (h : A i=A j) : i=j := by dsimp [A] at h; omega
  have echo {n : Nat} (w : Int→Fin n) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have bStep (i : Nat) : B i+(texWindowTemplateBMotion reverse).delta=B (i+1) := by
    cases reverse <;> simp [B,texWindowTemplateBAddress,texWindowTemplateBMotion,Motion.delta] <;> omega
  have bZero : B 0=c.headB := by cases reverse <;> simp [B,texWindowTemplateBAddress]
  have frames (t : Nat) (ht : t≤m) :
      (R t).state=(if t=m then 1 else 0) ∧
      (R t).headA=A (min t (m-1)) ∧ (R t).headB=B (min t used) ∧
      (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ i<t,(R t).tapeA (A i)=texEpochIncomingSlotPut hp E lane (c.tapeA (A i)) (value i)) ∧
      (∀ z,(∀ i<t,z≠A i) → (R t).tapeA z=c.tapeA z) := by
    induction t with
    | zero =>
      have aZero : A 0=c.headA := Int.add_zero _
      refine ⟨entry.trans (ite_eq_right (Nat.ne_of_lt mp)).symm,?_,?_,rfl,?_,?_,?_,?_⟩
      · rw [Nat.zero_min,aZero]; rfl
      · rw [Nat.zero_min,bZero]; rfl
      · change ownsA c.headA
        rw [←aZero]; exact (leaseA 0 mp).1
      · change ownsB c.headB
        rw [←bZero]; exact leaseB 0 (Nat.zero_le _)
      · intro i impossible; exact (Nat.not_lt_zero _ impossible).elim
      · intro z _; rfl
    | succ t ih =>
      have inside : t<m := by omega
      obtain ⟨mode,atA,atB,heldB,_,_,wrote,outside⟩ := ih (Nat.le_of_lt inside)
      rw [ite_eq_right (Nat.ne_of_lt inside)] at mode
      have idx : min t (m-1)=t := by omega
      rw [idx] at atA
      have fresh : (R t).tapeA (A t)=c.tapeA (A t) :=
        outside _ (fun i hi eq=> (Nat.ne_of_gt hi) (inject t i eq))
      let word := texEpochIncomingSlotPut hp E lane (c.tapeA (A t)) (value t)
      have row : T (R t).state ((R t).tapeA (R t).headA) ((R t).tapeB (R t).headB)=
          ⟨if t+1=m then 1 else 0,word,c.tapeB (B (min t used)),
            if t+1=m then .stay else .right,
            if t<used then texWindowTemplateBMotion reverse else .stay⟩ := by
        rw [mode,atA,atB,heldB,fresh]
        have prefAt : prefRead (c.tapeA (A t))=decide (t<used) := (template t inside).1
        have capAt : cap (c.tapeA (A t))=decide (t+1=m) := (template t inside).2
        by_cases live : t<used
        · have small : t≤used := Nat.le_of_lt live
          simp [T,texEpochAssignIncomingLaneTable,prefAt,capAt,word,value,live,Nat.min_eq_left small]
        · simp [T,texEpochAssignIncomingLaneTable,prefAt,capAt,word,value,live]
      have nextA : A t+(if t+1=m then Motion.stay else .right).delta=A (min (t+1) (m-1)) := by
        by_cases last : t+1=m
        · have endIdx : min (t+1) (m-1)=t := by omega
          rw [ite_eq_left last,endIdx]
          exact Int.add_zero _
        · have endIdx : min (t+1) (m-1)=t+1 := by omega
          rw [ite_eq_right last,endIdx]
          dsimp [A,Motion.delta]
          exact Int.add_assoc _ _ _
      have nextB : B (min t used)+(if t<used then texWindowTemplateBMotion reverse else .stay).delta=
          B (min (t+1) used) := by
        by_cases live : t<used
        · rw [ite_eq_left live,Nat.min_eq_left (Nat.le_of_lt live),Nat.min_eq_left (by omega : t+1≤used)]
          exact bStep t
        · have done : used≤t := by omega
          rw [ite_eq_right live,Nat.min_eq_right done,Nat.min_eq_right (by omega : used≤t+1)]
          exact Int.add_zero _
      have next : R (t+1)=⟨if t+1=m then 1 else 0,overwrite (R t).tapeA (A t) word,
          c.tapeB,A (min (t+1) (m-1)),B (min (t+1) used)⟩ := by
        change step T (R t)=_
        unfold step
        dsimp only
        rw [row,atA,atB,heldB,echo,nextA,nextB]
      rw [next]
      have aBound : min (t+1) (m-1)<m := by omega
      refine ⟨rfl,rfl,rfl,rfl,(leaseA _ aBound).1,leaseB _ (Nat.min_le_right _ _),?_,?_⟩
      · intro i hi
        change overwrite (R t).tapeA (A t) word (A i)=_
        by_cases same : i=t
        · subst i; rw [overwrite,ite_eq_left rfl]
        · rw [overwrite,ite_eq_right (fun e=>same (inject i t e))]
          exact wrote i (by omega)
      · intro z off
        change overwrite (R t).tapeA (A t) word z=c.tapeA z
        rw [overwrite,ite_eq_right (off t (by omega))]
        exact outside z (fun i hi=>off i (by omega))
  refine ⟨frames,?_,?_,?_⟩
  · intro i hi
    rw [(frames m (Nat.le_refl _)).2.2.2.2.2.2.1 i hi]
    exact ((texEpochIncomingSlotPutFields hp E lane (c.tapeA (A i)) (value i)).2 lane).trans (ite_eq_left rfl)
  · intro t ht z
    classical
    by_cases hit : ∃ i<t,z=A i
    · obtain ⟨i,hi,rfl⟩ := hit
      rw [(frames t ht).2.2.2.2.2.2.1 i hi]
      exact (texEpochIncomingSlotPutFields hp E lane (c.tapeA (A i)) (value i)).1
    · rw [(frames t ht).2.2.2.2.2.2.2 z (fun i hi eq=>hit ⟨i,hi,eq⟩)]
  · intro t ht j ne z
    classical
    by_cases hit : ∃ i<t,z=A i
    · obtain ⟨i,hi,rfl⟩ := hit
      rw [(frames t ht).2.2.2.2.2.2.1 i hi]
      exact ((texEpochIncomingSlotPutFields hp E lane (c.tapeA (A i)) (value i)).2 j).trans (ite_eq_right ne)
    · rw [(frames t ht).2.2.2.2.2.2.2 z (fun i hi eq=>hit ⟨i,hi,eq⟩)]

end TwoTapes.Physical.Preparation
