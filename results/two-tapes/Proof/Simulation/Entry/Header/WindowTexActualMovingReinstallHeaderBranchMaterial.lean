module
public import WindowTexActualMovingReinstallHeaderRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal existing reinstall physical rows, with the actual
token-false producing stay row retagged to the distinct original
entry-zero terminal 2. A positive last token reaches terminal 1;
all writes, motions and paid clocks are unchanged. -/
def texActualMovingReinstallHeaderBranchTableMaterial {a p b k r : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) :
    Table 3 a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let H := texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
  fun q x y=>if q=0 then
    if H.token y then
      ⟨if H.last y then 1 else 0,x,texEpochLaneGuidePutAll D hg (H.put y (H.first y) (H.last y)) (fun _=>false),.stay,.right⟩
    else ⟨2,x,texEpochLaneGuidePutAll D hg y (fun _=>false),.stay,.stay⟩
  else ⟨q,x,y,.stay,.stay⟩

/-- The two active physical rows differ only in the terminal
finite-control label on an actual false token. -/
theorem texActualMovingReinstallHeaderBranchPhysicalRowsMaterial {a p b k r : Nat}
    (hd:0<2*(p*(UnitRulerB b))) (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (D:(Fin (k+1)→Bool)≃Fin r) (hg:0<r)
    (x:Fin a) (y:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
    let old:=texOriginalActualMovingReinstallHeaderTable hd hr D hg 0 x y
    let next:=texActualMovingReinstallHeaderBranchTableMaterial hd hr D hg 0 x y
    next.writeA=old.writeA ∧ next.writeB=old.writeB ∧ next.moveA=old.moveA ∧ next.moveB=old.moveB ∧
    next.state=(if H.token y then if H.last y then 1 else 0 else 2) ∧
    old.state=(if H.token y then if H.last y then 1 else 0 else 1) := by
  intro H old next
  dsimp only [old,next,texOriginalActualMovingReinstallHeaderTable,texActualMovingReinstallHeaderBranchTableMaterial]
  rw [ite_eq_left rfl]
  by_cases token:H.token y=true
  · rw [show (texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)).token y=true from token]
    simp only [ite_true]
    by_cases last:H.last y=true
    · simp [H,last]
    · simp [H,last]
  · have no:H.token y=false:=Bool.eq_false_iff.mpr token
    rw [show (texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)).token y=false from no]
    simp

/-- Actual initial header chart is supplied by the returned
earlier sibling and current regional physical custody. Reauthor
exactly the existing e tokens (or a genuine empty header), not
a clock-selected artificial row. Every prefix is measured. -/
theorem texActualMovingReinstallHeaderBranchMeasuredMaterial {a p b k r : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r)
    (c : Configuration 3 a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (entry : c.state=0)
    (Bc : Int) (e : Nat) (atChild : c.headB=Bc)
    (chart : let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
      (∀ i<e,let w:=c.tapeB (Bc+Int.ofNat i);
        H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
      (e=0 → H.token (c.tapeB Bc)=false))
    (ownsA ownsB writesB : Int → Prop) (park : ownsA c.headA)
    (lease : ∀ i≤e,ownsB (Bc+Int.ofNat i))
    (writeLease : ∀ i<max e 1,writesB (Bc+Int.ofNat i)) :
    let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
    let T:=texActualMovingReinstallHeaderBranchTableMaterial (a:=a) hd hr D hg
    let R:=run T c
    let paid:=max e 1
    let y:=R paid
    (∀ t<paid,(R t).state=0) ∧ y.state=(if e=0 then 2 else 1) ∧ y.headA=c.headA ∧ y.headB=Bc+Int.ofNat e ∧ y.tapeA=c.tapeA ∧
    (∀ i<e,let w:=y.tapeB (Bc+Int.ofNat i); H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
    (e=0 → H.token (y.tapeB Bc)=false) ∧
    (∀ z,(H.token (y.tapeB z),H.first (y.tapeB z),H.last (y.tapeB z))=
      (H.token (c.tapeB z),H.first (c.tapeB z),H.last (c.tapeB z))) ∧
    (∀ i<paid,∀ j,texEpochLaneGuideRead D hg (y.tapeB (Bc+Int.ofNat i)) j=false) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,(∀ i<paid,z≠Bc+Int.ofNat i) → y.tapeB z=c.tapeB z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro H T R paid y
  let keep:=fun (x : Configuration 3 a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))=>
    ∀ z,(H.token (x.tapeB z),H.first (x.tapeB z),H.last (x.tapeB z))=
      (H.token (c.tapeB z),H.first (c.tapeB z),H.last (c.tapeB z))
  have echo {n : Nat} (f : Int → Fin n) (z : Int) : overwrite f z (f z)=f := by
    funext i; by_cases eq : i=z <;> simp [overwrite,eq]
  have all (t : Nat) (ht : t≤paid) :
      (R t).state=(if t=paid then (if e=0 then 2 else 1) else 0) ∧ (R t).headA=c.headA ∧ (R t).headB=Bc+Int.ofNat (min t e) ∧
      (R t).tapeA=c.tapeA ∧ keep (R t) ∧
      (∀ i<t,∀ j,texEpochLaneGuideRead D hg ((R t).tapeB (Bc+Int.ofNat i)) j=false) ∧
      (∀ z,texEpochRecordLeftRead hg ((R t).tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
      (∀ z,(∀ i<t,z≠Bc+Int.ofNat i) → (R t).tapeB z=c.tapeB z) := by
    induction t with
    | zero =>
      have np : (0:Nat)≠paid := by dsimp [paid]; omega
      refine ⟨?_,rfl,?_,rfl,fun _=>rfl,?_,fun _=>rfl,fun _ _=>rfl⟩
      · rw [ite_eq_right np]
        change c.state=0
        exact entry
      · simpa [atChild]
      · intro i h; omega
    | succ t ih =>
      have lt : t<paid := by omega
      have te : t≤e := by dsimp [paid] at lt; omega
      obtain ⟨mode,a,b,ta,letters,zero,left,off⟩ := ih lt.le
      rw [ite_eq_right (Nat.ne_of_lt lt)] at mode
      rw [Nat.min_eq_left te] at b
      let x:=R t
      let w:=x.tapeB x.headB
      have _grant:writesB x.headB:=by
        change writesB (R t).headB
        rw [b]
        exact writeLease t lt
      have header : H.token w=decide (0<e) ∧ (H.token w=true → H.last w=decide (t+1=e)) := by
        have h := letters (Bc+Int.ofNat t)
        have xb:x.headB=Bc+Int.ofNat t:=b
        have tokEq:H.token w=H.token (c.tapeB (Bc+Int.ofNat t)):=by
          change H.token (x.tapeB x.headB)=_
          rw [xb]
          exact congrArg Prod.fst h
        have lastEq:H.last w=H.last (c.tapeB (Bc+Int.ofNat t)):=by
          change H.last (x.tapeB x.headB)=_
          rw [xb]
          exact congrArg (fun z=>z.2.2) h
        by_cases pos:0<e
        · have tl:t<e:=by dsimp [paid] at lt; rw [Nat.max_eq_left (by omega : 1≤e)] at lt; exact lt
          exact ⟨tokEq.trans ((chart.1 t tl).1.trans (decide_eq_true_eq.mpr pos).symm),
            fun _=>lastEq.trans (chart.1 t tl).2.2⟩
        · have ez:e=0:=by omega
          have tz:t=0:=by omega
          have addr:Bc+Int.ofNat t=Bc:=by rw [tz]; exact Int.add_zero _
          have falseTok:H.token w=false:=tokEq.trans (by rw [addr]; exact chart.2 ez)
          refine ⟨falseTok.trans (decide_eq_false_iff_not.mpr pos).symm,?_⟩
          intro htrue
          rw [falseTok] at htrue
          contradiction
      let upd := texEpochLaneGuidePutAll D hg (if H.token w then H.put w (H.first w) (H.last w) else w) (fun _=>false)
      have row : T x.state (x.tapeA x.headA) w=
          ⟨if t+1=paid then (if e=0 then 2 else 1) else 0,x.tapeA x.headA,upd,.stay,if 0<e then .right else .stay⟩ := by
        change T (R t).state _ _=_
        rw [mode]
        unfold T texActualMovingReinstallHeaderBranchTableMaterial
        rw [ite_eq_left rfl]
        by_cases pos : 0<e
        · have tok : H.token w=true := header.1.trans (decide_eq_true_eq.mpr pos)
          have last := header.2 tok
          rw [tok,last]
          have bill : paid=e := Nat.max_eq_left (by omega)
          rw [bill]
          simp [upd,tok,Nat.ne_of_gt pos]
          rw [←last]
        · have tok : H.token w=false := header.1.trans (decide_eq_false_iff_not.mpr pos)
          have ez:e=0 := by omega
          have bill : paid=1 := by dsimp [paid]; rw [ez]; decide
          have done : t+1=paid := by omega
          rw [tok,ite_eq_right pos,ite_eq_left done,ite_eq_left ez]; simp [upd,tok]
      have actual : R (t+1)=⟨if t+1=paid then (if e=0 then 2 else 1) else 0,x.tapeA,overwrite x.tapeB x.headB upd,x.headA,
          x.headB+(if 0<e then Motion.right else .stay).delta⟩ := by
        change step T x=_
        unfold step
        rw [row]
        dsimp only
        rw [echo,show x.headA+Motion.stay.delta=x.headA by simp [Motion.delta]]
      have move : x.headB+(if 0<e then Motion.right else .stay).delta=Bc+Int.ofNat (min (t+1) e) := by
        change (R t).headB+_=_
        rw [b]
        by_cases pos : 0<e
        · have le : t+1≤e := by dsimp [paid] at lt; omega
          rw [ite_eq_left pos,Nat.min_eq_left le]
          simp [Motion.delta]; omega
        · have ez:e=0 := by omega
          have tz:t=0 := by omega
          rw [ite_eq_right pos,ez,tz,Nat.min_eq_right (by omega)]
          simp [Motion.delta]
      have f := texOriginalActualMovingReinstallHeaderLetter hd hr D hg w
      rw [actual]
      refine ⟨rfl,a,move,ta,?_,?_,?_,?_⟩
      · intro z
        by_cases atCell : z=x.headB
        · subst z
          change (H.token (overwrite x.tapeB x.headB upd x.headB),H.first (overwrite x.tapeB x.headB upd x.headB),H.last (overwrite x.tapeB x.headB upd x.headB))=_
          rw [overwrite,ite_eq_left rfl]; exact f.1.trans (letters x.headB)
        · change (H.token (overwrite x.tapeB x.headB upd z),H.first (overwrite x.tapeB x.headB upd z),H.last (overwrite x.tapeB x.headB upd z))=_
          rw [overwrite,ite_eq_right atCell]; exact letters z
      · intro i hi j
        by_cases here : i=t
        · subst i
          change texEpochLaneGuideRead D hg (overwrite x.tapeB x.headB upd (Bc+Int.ofNat t)) j=false
          rw [←b,overwrite,ite_eq_left rfl]
          exact f.2.2.2.2 j
        · have old : i<t := by omega
          have ne : Bc+Int.ofNat i≠x.headB := by
            intro eq
            have eq':Bc+Int.ofNat i=Bc+Int.ofNat t:=eq.trans b
            exact here (Int.ofNat_inj.mp (Int.add_left_cancel eq'))
          change texEpochLaneGuideRead D hg (overwrite x.tapeB x.headB upd (Bc+Int.ofNat i)) j=false
          rw [overwrite,ite_eq_right ne]
          exact zero i old j
      · intro z; by_cases atCell : z=x.headB
        · subst z; change texEpochRecordLeftRead hg (overwrite x.tapeB x.headB upd x.headB)=_
          rw [overwrite,ite_eq_left rfl]; exact f.2.2.2.1.trans (left x.headB)
        · change texEpochRecordLeftRead hg (overwrite x.tapeB x.headB upd z)=_
          rw [overwrite,ite_eq_right atCell]; exact left z
      · intro z away
        have ne : z≠x.headB := by change _≠(R t).headB; rw [b]; exact away t (Nat.lt_succ_self _)
        change overwrite x.tapeB x.headB upd z=c.tapeB z
        rw [overwrite,ite_eq_right ne]
        exact off z (fun i hi=>away i (by omega))
  have stop := all paid le_rfl
  refine ⟨?_,?_,stop.2.1,?_,stop.2.2.2.1,?_,?_,stop.2.2.2.2.1,stop.2.2.2.2.2.1,stop.2.2.2.2.2.2.1,
    stop.2.2.2.2.2.2.2,?_⟩
  · intro t ht; exact (all t ht.le).1.trans (ite_eq_right (Nat.ne_of_lt ht))
  · exact stop.1.trans (ite_eq_left rfl)
  · exact stop.2.2.1.trans (by rw [Nat.min_eq_right (by dsimp [paid]; omega)])
  · intro i hi
    have h:=stop.2.2.2.2.1 (Bc+Int.ofNat i)
    exact ⟨(congrArg Prod.fst h).trans (chart.1 i hi).1,
      (congrArg (fun z=>z.2.1) h).trans (chart.1 i hi).2.1,
      (congrArg (fun z=>z.2.2) h).trans (chart.1 i hi).2.2⟩
  · intro ez
    exact (congrArg Prod.fst (stop.2.2.2.2.1 Bc)).trans (chart.2 ez)
  · intro t ht
    have h:=all t ht
    rw [h.2.1,h.2.2.1]
    exact ⟨park,lease _ (Nat.min_le_right _ _)⟩

end TwoTapes.Physical.Preparation
