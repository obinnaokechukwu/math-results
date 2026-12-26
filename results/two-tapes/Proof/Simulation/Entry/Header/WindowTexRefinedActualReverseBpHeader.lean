module
public import WindowTexRefinedActualFullBpPut
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual return from reached headerEnd: one quiet physical row
clears that landing and moves left to the original last token.
The genuine first token selects stopping at Bp, setting its
dedicated bit. Every intervening actual header token is cleared.
A remains parked and existing outer B guide fields are echoed. -/
def texRefinedActualReverseBpHeaderTable {a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) :
    Table 3 a (TexEpochRecordGuideSize g*TexFixedArithFullB p b) := fun q x y=>
  let put := texRefinedActualFullBpPut hg h0 hc hb hp hB hbody hret
  let first := (texChildHeaderPackedWriter hbody).first
    (unitRulerOld hret (stationarySlotOld (texEpochRecordGuidePos hg) y))
  if q=0 then ⟨1,x,put y 0,.stay,.left⟩
  else if q=1 then
    if first then ⟨2,x,put y 1,.stay,.stay⟩
    else ⟨1,x,put y 0,.stay,.left⟩
  else ⟨q,x,y,.stay,.stay⟩

/-- Genuine original protected header first marker on the real
original h+i, not a stale guide. With positive s and actual
reached headerEnd, the paid s+1 rows return to h, author its
dedicated guide, clear every other original header cell plus
headerEnd, and hold the independent outer guide everywhere. -/
theorem texRefinedActualReverseBpHeaderMeasured {a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (c : Configuration 3 a (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (h : Int) (s : Nat) (positive : 0<s) (entry : c.state=0)
    (atEnd : c.headB=h+Int.ofNat s)
    (ownsA ownsB writeGuide : Int→Prop) :
    let read:=texRefinedActualFullBpRead hg h0 hc hb hp hB hbody hret
    let first := fun y : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)=>
      (texChildHeaderPackedWriter hbody).first
        (unitRulerOld hret (stationarySlotOld (texEpochRecordGuidePos hg) y))
    (∀ i<s,first (c.tapeB (h+Int.ofNat i))=decide (i=0)) →
    ownsA c.headA → (∀ i≤s,ownsB (h+Int.ofNat i) ∧ writeGuide (h+Int.ofNat i)) →
    let T := texRefinedActualReverseBpHeaderTable hg h0 hc hb hp hB hbody hret
    let R := run T c
    let out := R (s+1)
    out.state=2 ∧ (∀ t<s+1,(R t).state≠2) ∧ out.headA=c.headA ∧ out.headB=h ∧ out.tapeA=c.tapeA ∧
    (∀ i≤s,read (out.tapeB (h+Int.ofNat i))=(if i=0 then 1 else 0)) ∧
    (∀ t≤s+1,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t<s+1,writeGuide (R t).headB) ∧
    (∀ t z,stationarySlotPayload (texEpochRecordGuidePos hg) ((R t).tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,z<h ∨ h+Int.ofNat s<z → out.tapeB z=c.tapeB z) := by
  intro read first chart aGrant bGrant T R out
  let put := texRefinedActualFullBpPut hg h0 hc hb hp hB hbody hret
  let addr (t : Nat) := h+Int.ofNat (s-t)
  let written (i : Nat) := if i=s then (1:Fin 2) else 0
  have holdA (w : Int→Fin a) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have inject (i j : Nat) (hi : i≤s) (hj : j≤s) (eq : addr i=addr j) : i=j := by
    have eqNat := Int.ofNat_inj.mp (Int.add_left_cancel eq)
    omega
  have frame (t : Nat) (ht : t≤s+1) :
      let x := R t
      x.state=(if t=0 then 0 else if t=s+1 then 2 else 1) ∧
      x.headA=c.headA ∧ x.headB=addr t ∧ x.tapeA=c.tapeA ∧
      (∀ i<t,read (x.tapeB (addr i))=written i) ∧
      (∀ z,(∀ i<t,z≠addr i)→x.tapeB z=c.tapeB z) := by
    induction t with
    | zero =>
      refine ⟨entry,rfl,?_,rfl,fun i hi=>(Nat.not_lt_zero i hi).elim,fun _ _=>rfl⟩
      change c.headB=h+Int.ofNat (s-0)
      exact atEnd
    | succ t ih =>
      have inside : t≤s := by omega
      let x := R t
      obtain ⟨mode,atA,atB,rawA,prior,exterior⟩ := ih (by omega)
      have pristine : x.tapeB (addr t)=c.tapeB (addr t) :=
        exterior _ (fun j hj eq=>(Nat.ne_of_gt hj) (inject t j inside (by omega) eq))
      have here : x.tapeB x.headB=c.tapeB (addr t) := by rw [atB]; exact pristine
      let ink := put (c.tapeB (addr t)) (written t)
      have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
          ⟨if t=s then 2 else 1,x.tapeA x.headA,ink,.stay,if t=s then .stay else .left⟩ := by
        by_cases zero : t=0
        · subst t
          have mode0 : x.state=0 := mode
          simp only [T,texRefinedActualReverseBpHeaderTable,mode0,ite_true,here,
            ink,put,written,ite_eq_right (Nat.ne_of_lt positive)]
        · have live : x.state=1 := by
            rw [ite_eq_right zero,ite_eq_right (by omega : t≠s+1)] at mode
            exact mode
          have addrIn : s-t<s := by omega
          have mark : first (c.tapeB (addr t))=decide (t=s) := by
            have actual:=chart (s-t) addrIn
            change first (c.tapeB (addr t))=decide (s-t=0) at actual
            have test : s-t=0 ↔ t=s := by omega
            simpa only [test] using actual
          change texRefinedActualReverseBpHeaderTable hg h0 hc hb hp hB hbody hret x.state (x.tapeA x.headA) (x.tapeB x.headB)=_
          rw [live,here]
          unfold texRefinedActualReverseBpHeaderTable
          dsimp only
          have none : ¬(1:Fin 3)=0 := by decide
          rw [ite_eq_right none,ite_eq_left rfl]
          change (if first (c.tapeB (addr t)) then
            (⟨2,x.tapeA x.headA,put (c.tapeB (addr t)) 1,Motion.stay,Motion.stay⟩ : Instruction 3 a (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
            else ⟨1,x.tapeA x.headA,put (c.tapeB (addr t)) 0,Motion.stay,Motion.left⟩)=_
          rw [mark]
          by_cases last : t=s <;> simp [last,ink,written]
      have stateEq : (if t=s then (2:Fin 3) else 1)=(if t+1=0 then 0 else if t+1=s+1 then 2 else 1) := by
        by_cases last : t=s
        · simp [last]
        · simp [last]
      have stepB : addr t+(if t=s then Motion.stay else Motion.left).delta=addr (t+1) := by
        by_cases last : t=s
        · simp [last,addr,Motion.delta]
        · have strict : t<s := by omega
          change h+((s-t:Nat):Int)+(if t=s then Motion.stay else Motion.left).delta=h+((s-(t+1):Nat):Int)
          rw [ite_eq_right last]
          change h+((s-t:Nat):Int)+(-1)=h+((s-(t+1):Nat):Int)
          omega
      have next : R (t+1)=⟨(if t+1=0 then 0 else if t+1=s+1 then 2 else 1),c.tapeA,
        overwrite x.tapeB (addr t) ink,c.headA,addr (t+1)⟩ := by
        change step T x=_
        unfold step
        rw [row]
        dsimp only
        rw [holdA,rawA,atA,atB]
        change (⟨if t=s then 2 else 1,c.tapeA,overwrite x.tapeB (addr t) ink,c.headA+0,addr t+(if t=s then Motion.stay else Motion.left).delta⟩ : Configuration 3 a (TexEpochRecordGuideSize g*TexFixedArithFullB p b))=_
        rw [Int.add_zero,stateEq,stepB]
      rw [next]
      refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
      · intro i hi
        change read (overwrite x.tapeB (addr t) ink (addr i))=written i
        by_cases eq : i=t
        · subst i
          rw [overwrite,ite_eq_left rfl]
          exact (texRefinedActualFullBpPutFields hg h0 hc hb hp hB hbody hret _ _).1
        · rw [overwrite,ite_eq_right (fun same=>eq (inject i t (by omega) inside same))]
          exact prior i (by omega)
      · intro z off
        change overwrite x.tapeB (addr t) ink z=c.tapeB z
        rw [overwrite,ite_eq_right (off t (by omega))]
        exact exterior z (fun i hi=>off i (by omega))
  obtain ⟨done,atA,atB,words,marks,exterior⟩ := frame (s+1) (Nat.le_refl _)
  have home : out.headB=h := by simpa [out,addr] using atB
  refine ⟨by simpa [out] using done,?_,atA,home,words,?_,?_,?_,?_,?_⟩
  · intro t ht
    have h := (frame t ht.le).1
    by_cases zero : t=0
    · rw [ite_eq_left zero] at h
      rw [h]
      decide
    · rw [ite_eq_right zero,ite_eq_right (Nat.ne_of_lt ht)] at h
      rw [h]
      decide
  · intro i hi
    have idx : s-(s-i)=i := by omega
    have mark:=marks (s-i) (by omega)
    change read (out.tapeB (h+Int.ofNat (s-(s-i))))=(if s-i=s then 1 else 0) at mark
    have test : s-i=s ↔ i=0 := by omega
    rw [idx] at mark
    simpa only [test] using mark
  · intro t ht
    obtain ⟨_,A,B,_,_,_⟩ := frame t ht
    exact ⟨A.symm ▸ aGrant,B.symm ▸ (bGrant (s-t) (Nat.sub_le _ _)).1⟩
  · intro t ht
    have B := (frame t ht.le).2.2.1
    exact B.symm ▸ (bGrant (s-t) (Nat.sub_le _ _)).2
  · let obs : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)→Fin (TexEpochRecordGuideSize g) :=
      stationarySlotPayload (texEpochRecordGuidePos hg)
    have rowHold (q : Fin 3) (x : Fin a) (y : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
        obs (T q x y).writeB=obs y := by
      unfold T texRefinedActualReverseBpHeaderTable
      split
      · exact (texRefinedActualFullBpPutFields hg h0 hc hb hp hB hbody hret y 0).2.1
      · split
        · dsimp only
          split
          · exact (texRefinedActualFullBpPutFields hg h0 hc hb hp hB hbody hret y 1).2.1
          · exact (texRefinedActualFullBpPutFields hg h0 hc hb hp hB hbody hret y 0).2.1
        · rfl
    intro t z
    change obs ((R t).tapeB z)=obs (c.tapeB z)
    induction t with
    | zero => rfl
    | succ t ih =>
      let x := R t
      change obs (overwrite x.tapeB x.headB
        (T x.state (x.tapeA x.headA) (x.tapeB x.headB)).writeB z)=obs (c.tapeB z)
      by_cases hit : z=x.headB
      · rw [overwrite,ite_eq_left hit]
        exact (rowHold x.state (x.tapeA x.headA) (x.tapeB x.headB)).trans (by rw [←hit]; exact ih)
      · rw [overwrite,ite_eq_right hit]
        exact ih
  · intro z off
    apply exterior z
    intro i hi eq
    change z=h+((s-i:Nat):Int) at eq
    have bound : s-i≤s := Nat.sub_le _ _
    rcases off with low|high
    · omega
    · change h+(s:Int)<z at high
      omega

end TwoTapes.Physical.Preparation
