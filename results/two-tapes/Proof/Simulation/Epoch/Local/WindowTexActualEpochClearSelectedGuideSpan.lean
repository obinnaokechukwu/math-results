module
public import WindowTexActualEpochClearSelectedStationaryGuide
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact actual selected outer logical guide clear for any
genuine bounded left-marked physical span. For W use span=6m,
including the actual final low cell, independently of parity
of m. Same real two-state physical table as stationary clear;
the original logical mark/data and every other guide are held. -/
theorem texEpochActuallyClearsSelectedGuideSpan {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (span : Nat) (entry : c.state=0)
    (chart : ∀ i≤span,texEpochRecordLeftRead hg (c.tapeB (c.headB-Int.ofNat i))=decide (i=span))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤span,ownsB (c.headB-Int.ofNat i) ∧ writesB (c.headB-Int.ofNat i)) :
    let T:=texEpochClearSelectedStationaryGuideTable (a:=a) (b:=b) D hg lane
    let paid:=span+1
    let R:=run T c
    let y:=R paid
    (∀ t<paid,(R t).state=0) ∧ y.state=1 ∧ y.headA=c.headA ∧ y.headB=c.headB-Int.ofNat (span) ∧
    (∀ t≤paid,(R t).tapeA=c.tapeA ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤paid,∀ z,stationarySlotOld (texEpochRecordGuidePos hg) ((R t).tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
      texEpochRecordLeftRead hg ((R t).tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      ∀ j : Fin (k+1),j≠lane.castSucc→texEpochLaneGuideRead D hg ((R t).tapeB z) j=
        texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ i≤span,texEpochLaneGuideRead D hg (y.tapeB (c.headB-Int.ofNat i)) lane.castSucc=false) ∧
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
      (R t).headA=c.headA ∧ (R t).headB=c.headB-Int.ofNat (min t (span)) ∧ (R t).tapeA=c.tapeA ∧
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
      · change c.headB=c.headB-Int.ofNat (min 0 (span))
        simp
      · intro z
        exact ⟨rfl,rfl,fun _ _=>rfl⟩
      · intro i hi
        exact (Nat.not_lt_zero _ hi).elim
      · intro z _
        rfl
    | succ t ih =>
      have lt : t<paid := by omega
      have cap : t≤span := by dsimp [paid] at lt; omega
      obtain ⟨mode,a,b,tapeA,kept,earlier,outside⟩ := ih lt.le
      rw [ite_eq_right (Nat.ne_of_lt lt)] at mode
      rw [Nat.min_eq_left cap] at b
      let v:=R t
      let w:=v.tapeB v.headB
      let out:=texEpochLaneGuidePut D hg w lane.castSucc false
      have mark : texEpochRecordLeftRead hg w=decide (t=span) := by
        change texEpochRecordLeftRead hg (v.tapeB v.headB)=_
        rw [(kept v.headB).2.1,b,chart t cap]
      have row : T v.state (v.tapeA v.headA) w=
          ⟨if t=span then 1 else 0,v.tapeA v.headA,out,.stay,
            if t=span then .stay else .left⟩ := by
        change T (R t).state _ _=_
        rw [mode]
        unfold T texEpochClearSelectedStationaryGuideTable
        rw [ite_eq_left rfl,mark]
        by_cases edge : t=span <;> simp [edge,out]
      have actual : R (t+1)=⟨if t=span then 1 else 0,v.tapeA,
          overwrite v.tapeB v.headB out,v.headA,
          v.headB+(if t=span then Motion.stay else .left).delta⟩ := by
        change step T v=_
        unfold step
        rw [row]
        dsimp only
        rw [echo]
        simp [Motion.delta]
      have tm : (t=span)↔t+1=paid := by dsimp [paid]; omega
      have nextB : v.headB+(if t=span then Motion.stay else .left).delta=
          c.headB-Int.ofNat (min (t+1) (span)) := by
        change (R t).headB+_=_
        rw [b]
        by_cases edge : t=span
        · rw [ite_eq_left edge,Nat.min_eq_right (by omega)]
          simp [edge,Motion.delta]
        · rw [ite_eq_right edge,Nat.min_eq_left (by omega)]
          simp only [Motion.delta,Int.ofNat_eq_natCast]
          omega
      have fields:=texEpochLaneGuidePutFields D hg w lane.castSucc false
      rw [actual]
      refine ⟨?_,a,nextB,tapeA,?_,?_,?_⟩
      · change (if t=span then 1 else (0:Fin 2))=(if t+1=paid then 1 else 0)
        by_cases edge : t=span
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
