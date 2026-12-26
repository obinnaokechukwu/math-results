module
public import WindowTexActualEpochLaneGuideLens
public import WindowUnarySignedRulerDrive
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Distinct final stationary reverse seek. During the existing
paid descent from the genuine raw record-end, author the allowed
nonlogical high guide exactly from that independent raw tag.
The original record-left controls stopping. Every logical lane,
original raw word, and original record-left remains unchanged. -/
def texActualStationaryHighAuthorReverseSeekTableMaterial {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (recordEnd : Fin b→Bool) :
    Table 2 a (TexEpochRecordGuideSize r*b) :=
  fun q x y=>
    if q=0 then
      ⟨if texEpochRecordLeftRead hg y then 1 else 0,x,
        texEpochLaneGuidePut D hg y (Fin.last k) (recordEnd (stationarySlotOld (texEpochRecordGuidePos hg) y)),.stay,
        if texEpochRecordLeftRead hg y then .stay else .left⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Actual same-width, same-clock physical stationary reverse
scan. Each visited address receives the true raw RecordEnd bit,
so the high chart is measured, not assumed from an old guide.
Explicit write grants on the exact stationary record. -/
theorem texActualStationaryHighAuthorReverseSeekMeasuredMaterial {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (recordEnd : Fin b→Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (L : Nat) (entry : c.state=0)
    (chart : ∀ i≤4*L,texEpochRecordLeftRead hg (c.tapeB (c.headB-Int.ofNat i))=decide (i=4*L))
    (endChart : ∀ i≤4*L,recordEnd (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB-Int.ofNat i)))=decide (i=0))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤4*L,ownsB (c.headB-Int.ofNat i) ∧ writesB (c.headB-Int.ofNat i)) :
    let T:=texActualStationaryHighAuthorReverseSeekTableMaterial (a:=a) (b:=b) D hg recordEnd
    let paid:=4*L+1
    let R:=run T c
    let y:=R paid
    (∀ t<paid,(R t).state=0) ∧ y.state=1 ∧ y.headA=c.headA ∧ y.headB=c.headB-Int.ofNat (4*L) ∧
    (∀ t≤paid,(R t).tapeA=c.tapeA ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤paid,∀ z,stationarySlotOld (texEpochRecordGuidePos hg) ((R t).tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
      texEpochRecordLeftRead hg ((R t).tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      ∀ j : Fin (k+1),j≠(Fin.last k)→texEpochLaneGuideRead D hg ((R t).tapeB z) j=
        texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ i≤4*L,texEpochLaneGuideRead D hg (y.tapeB (c.headB-Int.ofNat i)) (Fin.last k)=decide (i=0)) ∧
    (∀ t≤paid,∀ z,¬writesB z→(R t).tapeB z=c.tapeB z) := by
  intro T paid R y
  let keep:=fun (v : Configuration 2 a (TexEpochRecordGuideSize r*b))=>
    ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (v.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
      texEpochRecordLeftRead hg (v.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      ∀ j : Fin (k+1),j≠(Fin.last k)→texEpochLaneGuideRead D hg (v.tapeB z) j=
        texEpochLaneGuideRead D hg (c.tapeB z) j
  have echo {q : Nat} (w : Int→Fin q) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have all (t : Nat) (ht : t≤paid) :
      (R t).state=(if t=paid then 1 else 0) ∧
      (R t).headA=c.headA ∧ (R t).headB=c.headB-Int.ofNat (min t (4*L)) ∧ (R t).tapeA=c.tapeA ∧
      keep (R t) ∧
      (∀ i<t,texEpochLaneGuideRead D hg ((R t).tapeB (c.headB-Int.ofNat i)) (Fin.last k)=decide (i=0)) ∧
      (∀ z,¬writesB z→(R t).tapeB z=c.tapeB z) := by
    induction t with
    | zero =>
      have nz : (0:Nat)≠paid := by dsimp [paid]; omega
      refine ⟨?_,rfl,?_,rfl,?_,?_,?_⟩
      · change c.state=(if 0=paid then 1 else 0)
        rw [ite_eq_right nz]
        exact entry
      · change c.headB=c.headB-Int.ofNat (min 0 (4*L))
        simp
      · intro z
        exact ⟨rfl,rfl,fun _ _=>rfl⟩
      · intro i hi
        exact (Nat.not_lt_zero _ hi).elim
      · intro z _
        rfl
    | succ t ih =>
      have lt : t<paid := by omega
      have cap : t≤4*L := by dsimp [paid] at lt; omega
      obtain ⟨mode,a,b,tapeA,kept,earlier,outside⟩ := ih lt.le
      rw [ite_eq_right (Nat.ne_of_lt lt)] at mode
      rw [Nat.min_eq_left cap] at b
      let v:=R t
      let w:=v.tapeB v.headB
      let newBit:=recordEnd (stationarySlotOld (texEpochRecordGuidePos hg) w)
      let out:=texEpochLaneGuidePut D hg w (Fin.last k) newBit
      have wrote : newBit=decide (t=0) := by
        change recordEnd (stationarySlotOld (texEpochRecordGuidePos hg) (v.tapeB v.headB))=_
        rw [(kept v.headB).1,b]
        exact endChart t cap
      have mark : texEpochRecordLeftRead hg w=decide (t=4*L) := by
        change texEpochRecordLeftRead hg (v.tapeB v.headB)=_
        rw [(kept v.headB).2.1,b,chart t cap]
      have row : T v.state (v.tapeA v.headA) w=
          ⟨if t=4*L then 1 else 0,v.tapeA v.headA,out,.stay,
            if t=4*L then .stay else .left⟩ := by
        change T (R t).state _ _=_
        rw [mode]
        unfold T texActualStationaryHighAuthorReverseSeekTableMaterial
        rw [ite_eq_left rfl,mark]
        by_cases edge : t=4*L <;> simp [edge,out,newBit]
      have actual : R (t+1)=⟨if t=4*L then 1 else 0,v.tapeA,
          overwrite v.tapeB v.headB out,v.headA,
          v.headB+(if t=4*L then Motion.stay else .left).delta⟩ := by
        change step T v=_
        unfold step
        rw [row]
        dsimp only
        rw [echo]
        simp [Motion.delta]
      have tm : (t=4*L)↔t+1=paid := by dsimp [paid]; omega
      have nextB : v.headB+(if t=4*L then Motion.stay else .left).delta=
          c.headB-Int.ofNat (min (t+1) (4*L)) := by
        change (R t).headB+_=_
        rw [b]
        by_cases edge : t=4*L
        · rw [ite_eq_left edge,Nat.min_eq_right (by omega)]
          simp [edge,Motion.delta]
        · rw [ite_eq_right edge,Nat.min_eq_left (by omega)]
          simp only [Motion.delta,Int.ofNat_eq_natCast]
          omega
      have fields:=texEpochLaneGuidePutFields D hg w (Fin.last k) newBit
      rw [actual]
      refine ⟨?_,a,nextB,tapeA,?_,?_,?_⟩
      · change (if t=4*L then 1 else (0:Fin 2))=(if t+1=paid then 1 else 0)
        by_cases edge : t=4*L
        · have ends : t+1=paid := tm.mp edge
          rw [ite_eq_left edge,ite_eq_left ends]
        · have later : t+1≠paid := fun eq=>edge (tm.mpr eq)
          rw [ite_eq_right edge,ite_eq_right later]
      · intro z
        change stationarySlotOld (texEpochRecordGuidePos hg) (overwrite v.tapeB v.headB out z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
          texEpochRecordLeftRead hg (overwrite v.tapeB v.headB out z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
          ∀ j : Fin (k+1),j≠(Fin.last k)→texEpochLaneGuideRead D hg (overwrite v.tapeB v.headB out z) j=texEpochLaneGuideRead D hg (c.tapeB z) j
        by_cases eq : z=v.headB
        · rw [eq,overwrite,ite_eq_left rfl]
          exact ⟨fields.2.2.2.trans (kept v.headB).1,
            fields.2.2.1.trans (kept v.headB).2.1,
            fun j h=>(fields.2.1 j h).trans ((kept v.headB).2.2 j h)⟩
        · rw [overwrite,ite_eq_right eq]
          exact kept z
      · intro i hi
        by_cases eq : i=t
        · subst i
          change texEpochLaneGuideRead D hg (overwrite v.tapeB v.headB out (c.headB-Int.ofNat t)) (Fin.last k)=decide (t=0)
          rw [←b,overwrite,ite_eq_left rfl]
          exact fields.1.trans wrote
        · have old : i<t := by omega
          have ne : c.headB-Int.ofNat i≠v.headB := by
            change c.headB-Int.ofNat i≠(R t).headB
            rw [b]
            intro same
            exact eq (Int.ofNat_inj.mp ((Int.sub_right_inj c.headB).mp same))
          change texEpochLaneGuideRead D hg (overwrite v.tapeB v.headB out (c.headB-Int.ofNat i)) (Fin.last k)=decide (i=0)
          rw [overwrite,ite_eq_right ne]
          exact earlier i old
      · intro z no
        have ne : z≠v.headB := by
          intro eq
          apply no
          rw [eq]
          change writesB (R t).headB
          rw [b]
          exact (lease t cap).2
        change overwrite v.tapeB v.headB out z=c.tapeB z
        rw [overwrite,ite_eq_right ne]
        exact outside z no
  have fin:=all paid (Nat.le_refl _)
  refine ⟨?_,?_,fin.2.1,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact (all t ht.le).1.trans (ite_eq_right (Nat.ne_of_lt ht))
  · exact fin.1.trans (ite_eq_left rfl)
  · exact fin.2.2.1.trans (by rw [Nat.min_eq_right (by dsimp [paid]; omega)])
  · intro t ht
    have current:=all t ht
    refine ⟨current.2.2.2.1,?_,?_⟩
    · rw [current.2.1]
      exact park
    · rw [current.2.2.1]
      exact (lease _ (Nat.min_le_right _ _)).1
  · intro t ht z
    exact (all t ht).2.2.2.2.1 z
  · intro i hi
    exact fin.2.2.2.2.2.1 i (by dsimp [paid]; omega)
  · intro t ht z no
    exact (all t ht).2.2.2.2.2.2 z no

end TwoTapes.Physical.Preparation
