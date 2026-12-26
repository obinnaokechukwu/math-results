module
public import WindowTexActualEpochLaneGuideLens
public import WindowUnarySignedRulerDrive
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The paper's independent stationary writeback-flag clear. After
one logical lane's entering displacement has genuinely been read,
its existing outer stationary guide can be recycled as its
writeback component. All other logical entering guides, the
dedicated local high guide and the actual old record are retained.
This physical scan runs even for a zero-length incoming strip. -/
def texEpochClearSelectedStationaryGuideTable {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k) :
    Table 2 a (TexEpochRecordGuideSize r*b) :=
  fun q x y=>
    if q=0 then
      ⟨if texEpochRecordLeftRead hg y then 1 else 0,x,
        texEpochLaneGuidePut D hg y lane.castSucc false,.stay,
        if texEpochRecordLeftRead hg y then .stay else .left⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Complete actual selected stationary clear over its true
record-left chart. Every old raw B word, every other outer
guide, the independent record-left and A are preserved at every
paid prefix. The cost is independent of the selected strip use.
The address lease is the exact original stationary record. -/
theorem texEpochActuallyClearsSelectedStationaryGuide {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (L : Nat) (entry : c.state=0)
    (chart : ∀ i≤4*L,texEpochRecordLeftRead hg (c.tapeB (c.headB-Int.ofNat i))=decide (i=4*L))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤4*L,ownsB (c.headB-Int.ofNat i) ∧ writesB (c.headB-Int.ofNat i)) :
    let T:=texEpochClearSelectedStationaryGuideTable (a:=a) (b:=b) D hg lane
    let paid:=4*L+1
    let R:=run T c
    let y:=R paid
    (∀ t<paid,(R t).state=0) ∧ y.state=1 ∧ y.headA=c.headA ∧ y.headB=c.headB-Int.ofNat (4*L) ∧
    (∀ t≤paid,(R t).tapeA=c.tapeA ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤paid,∀ z,stationarySlotOld (texEpochRecordGuidePos hg) ((R t).tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
      texEpochRecordLeftRead hg ((R t).tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      ∀ j : Fin (k+1),j≠lane.castSucc→texEpochLaneGuideRead D hg ((R t).tapeB z) j=
        texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ i≤4*L,texEpochLaneGuideRead D hg (y.tapeB (c.headB-Int.ofNat i)) lane.castSucc=false) ∧
    (∀ t≤paid,∀ z,¬writesB z→(R t).tapeB z=c.tapeB z) := by
  intro T paid R y
  let keep:=fun (v : Configuration 2 a (TexEpochRecordGuideSize r*b))=>
    ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (v.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
      texEpochRecordLeftRead hg (v.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      ∀ j : Fin (k+1),j≠lane.castSucc→texEpochLaneGuideRead D hg (v.tapeB z) j=
        texEpochLaneGuideRead D hg (c.tapeB z) j
  have echo {q : Nat} (w : Int→Fin q) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have all (t : Nat) (ht : t≤paid) :
      (R t).state=(if t=paid then 1 else 0) ∧
      (R t).headA=c.headA ∧ (R t).headB=c.headB-Int.ofNat (min t (4*L)) ∧ (R t).tapeA=c.tapeA ∧
      keep (R t) ∧
      (∀ i<t,texEpochLaneGuideRead D hg ((R t).tapeB (c.headB-Int.ofNat i)) lane.castSucc=false) ∧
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
      let out:=texEpochLaneGuidePut D hg w lane.castSucc false
      have mark : texEpochRecordLeftRead hg w=decide (t=4*L) := by
        change texEpochRecordLeftRead hg (v.tapeB v.headB)=_
        rw [(kept v.headB).2.1,b,chart t cap]
      have row : T v.state (v.tapeA v.headA) w=
          ⟨if t=4*L then 1 else 0,v.tapeA v.headA,out,.stay,
            if t=4*L then .stay else .left⟩ := by
        change T (R t).state _ _=_
        rw [mode]
        unfold T texEpochClearSelectedStationaryGuideTable
        rw [ite_eq_left rfl,mark]
        by_cases edge : t=4*L <;> simp [edge,out]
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
      have fields:=texEpochLaneGuidePutFields D hg w lane.castSucc false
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
          ∀ j : Fin (k+1),j≠lane.castSucc→texEpochLaneGuideRead D hg (overwrite v.tapeB v.headB out z) j=texEpochLaneGuideRead D hg (c.tapeB z) j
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
          change texEpochLaneGuideRead D hg (overwrite v.tapeB v.headB out (c.headB-Int.ofNat t)) lane.castSucc=false
          rw [←b,overwrite,ite_eq_left rfl]
          exact fields.1
        · have old : i<t := by omega
          have ne : c.headB-Int.ofNat i≠v.headB := by
            change c.headB-Int.ofNat i≠(R t).headB
            rw [b]
            intro same
            exact eq (Int.ofNat_inj.mp ((Int.sub_right_inj c.headB).mp same))
          change texEpochLaneGuideRead D hg (overwrite v.tapeB v.headB out (c.headB-Int.ofNat i)) lane.castSucc=false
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
