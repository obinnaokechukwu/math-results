module
public import WindowTexActualEpochRootRecordEndSetterMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- On the true attained final loaded record column, author the end
bit in one paid row. Use the independently fresh left guide (not the
possibly stale end bit) to return over the actual record and clear
all other end bits including the first. The A head is parked; no
other B field is touched. The three states are independent of L. -/
def texActualEpochRootRecordEndReverseTableMaterial {a p b g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<g) :
    Table 3 a (TexEpochRecordGuideSize g*TexOriginalSharedFrameB p b) :=
  fun q x y=>
    if q=0 then
      ⟨1,x,texActualEpochRootRecordEndPutMaterial hp hd hh hr hg y 1,.stay,.left⟩
    else if q=1 then
      let edge:=texEpochRecordLeftRead hg y
      ⟨if edge then 2 else 1,x,texActualEpochRootRecordEndPutMaterial hp hd hh hr hg y 0,
        .stay,if edge then .stay else .left⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Exact measured end-only author and every physical prefix. The
current left guide and right-end reached head come from the epoch
loader, independently of the record-end digit being authored.
The returned first record column is at the same clock span+1.
All unchanged raw fields and writable exterior are explicitly held. -/
theorem texActualEpochRootRecordEndReverseMeasuredMaterial {a p b g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<g)
    (c : Configuration 3 a (TexEpochRecordGuideSize g*TexOriginalSharedFrameB p b))
    (span : Nat) (positive : 0<span) (entry : c.state=0)
    (chart : ∀ i≤span,texEpochRecordLeftRead hg (c.tapeB (c.headB-Int.ofNat i))=decide (i=span))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤span,ownsB (c.headB-Int.ofNat i) ∧ writesB (c.headB-Int.ofNat i)) :
    let T:=texActualEpochRootRecordEndReverseTableMaterial hp hd hh hr hg
    let paid:=span+1
    let R:=run T c
    let read:=texActualEpochRootRecordEndReadMaterial hd hh hr hg
    let keep:=texActualEpochRootRecordEndHeldMaterial hp hd hh hr hg
    let y:=R paid
    (∀ t<paid,(R t).state≠2) ∧ y.state=2 ∧ y.headA=c.headA ∧ y.headB=c.headB-Int.ofNat span ∧
    (∀ t≤paid,(R t).tapeA=c.tapeA ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤paid,∀ z,keep ((R t).tapeB z)=keep (c.tapeB z) ∧
      texEpochRecordLeftRead hg ((R t).tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ i≤span,read (y.tapeB (c.headB-Int.ofNat i))=(if i=0 then (1:Fin 2) else 0)) ∧
    (∀ t≤paid,∀ z,(∀ i<t,z≠c.headB-Int.ofNat i) → (R t).tapeB z=c.tapeB z) ∧
    ∀ t≤paid,∀ z,¬writesB z → (R t).tapeB z=c.tapeB z := by
  intro T paid R read keep y
  let held (v : Configuration 3 a (TexEpochRecordGuideSize g*TexOriginalSharedFrameB p b)) :=
    ∀ z,keep (v.tapeB z)=keep (c.tapeB z) ∧
      texEpochRecordLeftRead hg (v.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)
  have echo {q : Nat} (w : Int→Fin q) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have all (t : Nat) (ht : t≤paid) :
      (R t).state=(if t=0 then 0 else if t=paid then 2 else 1) ∧
      (R t).headA=c.headA ∧ (R t).headB=c.headB-Int.ofNat (min t span) ∧ (R t).tapeA=c.tapeA ∧
      held (R t) ∧
      (∀ i<t,read ((R t).tapeB (c.headB-Int.ofNat i))=(if i=0 then (1:Fin 2) else 0)) ∧
      ∀ z,(∀ i<t,z≠c.headB-Int.ofNat i) → (R t).tapeB z=c.tapeB z := by
    induction t with
    | zero =>
      refine ⟨?_,rfl,?_,rfl,?_,?_,?_⟩
      · change c.state=(if (0:Nat)=0 then 0 else if 0=paid then 2 else 1)
        rw [ite_eq_left rfl]
        exact entry
      · change c.headB=c.headB-Int.ofNat (min 0 span)
        simp
      · intro z
        exact ⟨rfl,rfl⟩
      · intro i hi
        exact (Nat.not_lt_zero _ hi).elim
      · intro z _
        rfl
    | succ t ih =>
      have lt : t<paid := by omega
      have cap : t≤span := by dsimp [paid] at lt; omega
      obtain ⟨mode,a,b,tapeA,kept,earlier,outside⟩ := ih lt.le
      rw [Nat.min_eq_left cap] at b
      let v:=R t
      let w:=v.tapeB v.headB
      let edge := if t=0 then (1:Fin 2) else 0
      let out:=texActualEpochRootRecordEndPutMaterial hp hd hh hr hg w edge
      have mark : texEpochRecordLeftRead hg w=decide (t=span) := by
        change texEpochRecordLeftRead hg (v.tapeB v.headB)=_
        rw [(kept v.headB).2,b,chart t cap]
      have row : T v.state (v.tapeA v.headA) w=
          ⟨if t=span then 2 else 1,v.tapeA v.headA,out,.stay,
            if t=span then .stay else .left⟩ := by
        change T (R t).state _ _=_
        by_cases first:t=0
        · have startMode : (R t).state=0 :=mode.trans (ite_eq_left first)
          have spanNZ : (0:Nat)≠span :=Nat.ne_of_lt positive
          rw [startMode]
          unfold T texActualEpochRootRecordEndReverseTableMaterial
          rw [ite_eq_left rfl]
          simp [first,spanNZ,out,edge]
        · have live : (R t).state=1 :=by
            rw [mode,ite_eq_right first,ite_eq_right (Nat.ne_of_lt lt)]
          rw [live]
          unfold T texActualEpochRootRecordEndReverseTableMaterial
          rw [ite_eq_right (show (1:Fin 3)≠0 by decide),ite_eq_left rfl,mark]
          by_cases last:t=span
          · have spanNZ : span≠0 :=Nat.ne_of_gt positive
            simp [last,spanNZ,out,edge]
          · simp [last,first,out,edge]
      have actual : R (t+1)=⟨if t=span then 2 else 1,v.tapeA,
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
          c.headB-Int.ofNat (min (t+1) span) := by
        change (R t).headB+_=_
        rw [b]
        by_cases last:t=span
        · rw [ite_eq_left last,Nat.min_eq_right (by omega)]
          simp [last,Motion.delta]
        · rw [ite_eq_right last,Nat.min_eq_left (by omega)]
          simp only [Motion.delta,Int.ofNat_eq_natCast]
          omega
      have fields:=texActualEpochRootRecordEndPutFieldsMaterial hp hd hh hr hg w edge
      rw [actual]
      refine ⟨?_,a,nextB,tapeA,?_,?_,?_⟩
      · change (if t=span then 2 else (1:Fin 3))=(if t+1=0 then 0 else if t+1=paid then 2 else 1)
        rw [ite_eq_right (Nat.succ_ne_zero t)]
        by_cases last:t=span
        · rw [ite_eq_left last,ite_eq_left (tm.mp last)]
        · rw [ite_eq_right last,ite_eq_right (fun eq=>last (tm.mpr eq))]
      · intro z
        change keep (overwrite v.tapeB v.headB out z)=keep (c.tapeB z) ∧
          texEpochRecordLeftRead hg (overwrite v.tapeB v.headB out z)=texEpochRecordLeftRead hg (c.tapeB z)
        by_cases eq:z=v.headB
        · rw [eq,overwrite,ite_eq_left rfl]
          exact ⟨fields.2.1.trans (kept v.headB).1,fields.2.2.trans (kept v.headB).2⟩
        · rw [overwrite,ite_eq_right eq]
          exact kept z
      · intro i hi
        by_cases eq:i=t
        · subst i
          change read (overwrite v.tapeB v.headB out (c.headB-Int.ofNat t))=edge
          rw [←b,overwrite,ite_eq_left rfl]
          exact fields.1
        · have old : i<t := by omega
          have ne : c.headB-Int.ofNat i≠v.headB := by
            change c.headB-Int.ofNat i≠(R t).headB
            rw [b]
            intro same
            exact eq (Int.ofNat_inj.mp ((Int.sub_right_inj c.headB).mp same))
          change read (overwrite v.tapeB v.headB out (c.headB-Int.ofNat i))=_
          rw [overwrite,ite_eq_right ne]
          exact earlier i old
      · intro z off
        have ne : z≠v.headB := by
          change z≠(R t).headB
          rw [b]
          exact off t (Nat.lt_succ_self t)
        change overwrite v.tapeB v.headB out z=c.tapeB z
        rw [overwrite,ite_eq_right ne]
        exact outside z (fun i hi=>off i (hi.trans (Nat.lt_succ_self t)))
  have fin:=all paid le_rfl
  have paidPos : 0<paid :=Nat.succ_pos span
  refine ⟨?_,?_,fin.2.1,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    have mode:=(all t ht.le).1
    by_cases zero:t=0
    · rw [ite_eq_left zero] at mode
      rw [mode]
      decide
    · rw [ite_eq_right zero,ite_eq_right (Nat.ne_of_lt ht)] at mode
      rw [mode]
      decide
  · exact fin.1.trans (by rw [ite_eq_right (Nat.ne_of_gt paidPos),ite_eq_left rfl])
  · exact fin.2.2.1.trans (by rw [Nat.min_eq_right (Nat.le_succ span)])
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
    exact fin.2.2.2.2.2.1 i (Nat.lt_succ_of_le hi)
  · intro t ht z off
    exact (all t ht).2.2.2.2.2.2 z off
  · intro t ht z no
    apply (all t ht).2.2.2.2.2.2 z
    intro i hi eq
    apply no
    rw [eq]
    exact (lease i (Nat.le_of_lt_succ (lt_of_lt_of_le hi ht))).2

end TwoTapes.Physical.Preparation
