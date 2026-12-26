module
public import WindowTexOriginalFailedDirectSerialActualLaneRun
public import WindowTexActualDirectSuffixOneLaneReturnsWithHomeCustodyMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalLateDirectWritebackPhysicalAView
public import WindowTexOriginalDirectActualAViewRun
public import WindowTexOriginalFixedGuidePlaneOldRun

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texOriginalFailedDirectWholeSlotActuallyReturns {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (kPos : 0<k)
    (c : Configuration 6 (2*(p*h)) (TexOriginalSharedFrameB p b))
    (Bp : Int) (s m L : Nat) (sPos : 0<s) (mPos : 0<m)
    (entry : c.state=5) (pose : c.headB=Bp+Int.ofNat s)
    (center : Fin k → Nat)
    (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (shortLo shortHi slotLo : Fin h → Bool)
    (oldHome : Fin (UnitRulerB b) → Bool) (headerLast : Fin (TexOriginalSharedFrameB p b) → Bool)
    (loChart : ∀ i<m,shortLo (stationaryTaggedSlotOld hp (c.tapeA (c.headA+Int.ofNat i)))=decide (i=0))
    (hiChart : ∀ i<m,shortHi (stationaryTaggedSlotOld hp (c.tapeA (c.headA+Int.ofNat i)))=decide (i+1=m))
    (slotGuide : ∀ i<4*m+1,slotLo (stationaryTaggedSlotOld hp (c.tapeA (c.headA+Int.ofNat i)))=
      decide (i=0))
    (endpoint : ∀ i<4*m+1,stationaryTaggedSlotLast (c.tapeA (c.headA+Int.ofNat i))=
      (if i+1=4*m+1 then (1 : Fin 2) else 0))
    (marked : ∀ j i,i≤4*L→(texSharedWindowLaneWord hp hd hh hr E (c.tapeB (c.headB+Int.ofNat i)) j).2=
      decide (i=center j))
    (protectedHome : ∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (c.tapeB (Bp+Int.ofNat i))))))=decide (i=0))
    (realHeader : ∀ i<s,headerLast (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (ownsA ownsB writeA : Int → Prop)
    (aLease : ∀ i<4*m+1,ownsA (c.headA+Int.ofNat i) ∧ writeA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (writeStationary : ∀ j i,i<4*m+1 → writeA (c.headB+Int.ofNat (center j-2*m+i))) :
    let n := 4*m+1
    let home := fun w : Fin (TexOriginalSharedFrameB p b)=>oldHome (stationaryTaggedSlotOld hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))))
    let bill := fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let lane := fun j : Fin k=>texActualDirectSuffixThreePredicateLaneCycleTable
      (fun w=>(texSharedWindowLaneWord hp hd hh hr E w j).2)
      (fun x=>shortLo (stationaryTaggedSlotOld hp x)) (fun x=>shortHi (stationaryTaggedSlotOld hp x))
      (fun x=>slotLo (stationaryTaggedSlotOld hp x))
      (texOriginalSharedRetainedWriteTable (h:=h) hp hd hh hr E j .right) home headerLast
    let seed := texOriginalFailedDirectSerialCfg (⟨0,kPos⟩ : Fin k) (texOriginalDirectSuffixSourceCfg c)
    let R := run (texOriginalFailedDirectSerialTable lane) seed
    let total := (List.ofFn bill).sum
    let out := R total
    let addr := fun (j : Fin k) i=>c.headB+Int.ofNat (center j-2*m+i)
    let word := texSharedWindowLaneWord hp hd hh hr E
    out.state.val=11*k ∧ out.headA=c.headA ∧ out.headB=c.headB ∧ out.tapeA=c.tapeA ∧
    (∀ j i,i<n → word (out.tapeB (addr j i)) j=
      E (stationaryTaggedSlotData hp (c.tapeA (c.headA+Int.ofNat i))) j) ∧
    (∀ j z,(∀ i<n,z≠addr j i) → word (out.tapeB z) j=word (c.tapeB z) j) ∧
    (∀ z,home (out.tapeB z)=home (c.tapeB z)) ∧
    ∀ i<s,out.tapeB (Bp+Int.ofNat i)=c.tapeB (Bp+Int.ofNat i) := by
  intro n home bill lane seed R total out addr word
  let clock := fun j : Nat=>((List.ofFn bill).take j).sum
  let nextMode := fun j : Nat=>if j<k then 11*j+5 else 11*k
  have schedule (j : Fin k) : clock (j.val+1)=clock j.val+bill j := by
    dsimp [clock]
    have ht : j.val<(List.ofFn bill).length := by simp
    rw [List.take_succ_eq_append_getElem ht,List.sum_append]
    simp
  have append (u v : Nat) : R (u+v)=run (texOriginalFailedDirectSerialTable lane) (R u) v := by
    induction v with
    | zero => rfl
    | succ v ih =>
      change step (texOriginalFailedDirectSerialTable lane) (R (u+v))=
        step (texOriginalFailedDirectSerialTable lane) (run (texOriginalFailedDirectSerialTable lane) (R u) v)
      rw [ih]
  have inv (j : Nat) (cap : j≤k) :
      let x := R (clock j)
      x.state.val=nextMode j ∧ x.headA=c.headA ∧ x.headB=c.headB ∧ x.tapeA=c.tapeA ∧
      (∀ l : Fin k,l.val<j → ∀ i<n,word (x.tapeB (addr l i)) l=
        E (stationaryTaggedSlotData hp (c.tapeA (c.headA+Int.ofNat i))) l) ∧
      (∀ l : Fin k,l.val<j → ∀ z,(∀ i<n,z≠addr l i) → word (x.tapeB z) l=word (c.tapeB z) l) ∧
      (∀ l : Fin k,j≤l.val → ∀ z,word (x.tapeB z) l=word (c.tapeB z) l) ∧
      (∀ z,home (x.tapeB z)=home (c.tapeB z)) ∧
      ∀ i<s,x.tapeB (Bp+Int.ofNat i)=c.tapeB (Bp+Int.ofNat i) := by
    induction j with
    | zero =>
      change seed.state.val=nextMode 0 ∧ _
      have mode : seed.state.val=nextMode 0 := by
        have sourceMode : (texOriginalDirectSuffixSourceCfg c).state=(5:Fin 11) := by
          unfold texOriginalDirectSuffixSourceCfg
          dsimp only
          have notFour : c.state≠4 := by rw [entry]; decide
          rw [ite_eq_right notFour]
          apply Fin.ext
          change c.state.val=5
          exact congrArg (fun z:Fin 6=>z.val) entry
        unfold seed texOriginalFailedDirectSerialCfg
        dsimp only
        rw [sourceMode]
        unfold texOriginalFailedDirectLaneImage nextMode
        rw [ite_eq_right (by decide : (5:Fin 11).val≠10),ite_eq_left kPos]
        rfl
      exact ⟨mode,rfl,rfl,rfl,fun _ h=>False.elim (Nat.not_lt_zero _ h),
        fun _ h=>False.elim (Nat.not_lt_zero _ h),fun _ _ _=>rfl,fun _=>rfl,fun _ _=>rfl⟩
    | succ j ih =>
      obtain ⟨mode,ha,hb,ta,staged,ext,unvisited,homeHeld,headerHeld⟩ := ih (by omega)
      let i : Fin k := ⟨j,by omega⟩
      let x := R (clock j)
      let loc : Configuration 6 (2*(p*h)) (TexOriginalSharedFrameB p b) :=
        ⟨5,x.tapeA,x.tapeB,x.headA,x.headB⟩
      have embedded : x=texOriginalFailedDirectSerialCfg i (texOriginalDirectSuffixSourceCfg loc) := by
        have sm : x.state=(texOriginalFailedDirectSerialCfg i (texOriginalDirectSuffixSourceCfg loc)).state := by
          apply Fin.ext
          change x.state.val=11*j+5
          exact mode.trans (ite_eq_left i.isLt)
        change x=⟨(texOriginalFailedDirectSerialCfg i (texOriginalDirectSuffixSourceCfg loc)).state,
          x.tapeA,x.tapeB,x.headA,x.headB⟩
        rw [←sm]
      have lo0 (t : Nat) (h : t<m) :
          shortLo (stationaryTaggedSlotOld hp (loc.tapeA (loc.headA+Int.ofNat t)))=decide (t=0) := by
        change shortLo (stationaryTaggedSlotOld hp (x.tapeA (x.headA+Int.ofNat t)))=_
        rw [show x.headA=c.headA from ha,show x.tapeA=c.tapeA from ta]
        exact loChart t h
      have hi0 (t : Nat) (h : t<m) :
          shortHi (stationaryTaggedSlotOld hp (loc.tapeA (loc.headA+Int.ofNat t)))=decide (t+1=m) := by
        change shortHi (stationaryTaggedSlotOld hp (x.tapeA (x.headA+Int.ofNat t)))=_
        rw [show x.headA=c.headA from ha,show x.tapeA=c.tapeA from ta]
        exact hiChart t h
      have slot0 (t : Nat) (h : t<n) :
          slotLo (stationaryTaggedSlotOld hp (loc.tapeA (loc.headA+Int.ofNat t)))=decide (t=0) := by
        change slotLo (stationaryTaggedSlotOld hp (x.tapeA (x.headA+Int.ofNat t)))=_
        rw [show x.headA=c.headA from ha,show x.tapeA=c.tapeA from ta]
        exact slotGuide t h
      have end0 (t : Nat) (h : t<n) :
          stationaryTaggedSlotLast (loc.tapeA (loc.headA+Int.ofNat t))=(if t+1=n then 1 else 0) := by
        change stationaryTaggedSlotLast (x.tapeA (x.headA+Int.ofNat t))=_
        rw [show x.headA=c.headA from ha,show x.tapeA=c.tapeA from ta]
        exact endpoint t h
      have mark0 (t : Nat) (h : t≤4*L) :
          (word (loc.tapeB (loc.headB+Int.ofNat t)) i).2=decide (t=center i) := by
        change (word (x.tapeB (x.headB+Int.ofNat t)) i).2=_
        rw [show x.headB=c.headB from hb,unvisited i (Nat.le_refl j)]
        exact marked i t h
      have bp0 (t : Nat) (h : t≤s+4*L) : home (loc.tapeB (Bp+Int.ofNat t))=decide (t=0) :=
        (homeHeld _).trans (protectedHome t h)
      have bh0 (t : Nat) (h : t<s) : headerLast (loc.tapeB (Bp+Int.ofNat t))=decide (t+1=s) :=
        (congrArg headerLast (headerHeld t h)).trans (realHeader t h)
      have ownA (t : Nat) (h : t<n) : ownsA (loc.headA+Int.ofNat t) ∧ writeA (loc.headA+Int.ofNat t) := by
        change ownsA (x.headA+Int.ofNat t) ∧ writeA (x.headA+Int.ofNat t)
        rw [show x.headA=c.headA from ha]
        exact aLease t h
      have writeB (t : Nat) (h : t<n) : writeA (loc.headB+Int.ofNat (center i-2*m+t)) := by
        change writeA (x.headB+Int.ofNat (center i-2*m+t))
        rw [show x.headB=c.headB from hb]
        exact writeStationary i t h
      obtain ⟨early,done,lastA,lastB,lastTape,update,holdOthers,outside,homeAfter,headerAfter⟩ :=
        texActualDirectSuffixOneLaneReturnsWithHomeCustodyMaterial hp hd hh hr E i loc Bp s m L (center i)
          sPos mPos rfl (hb.trans pose) (left i) (right i)
          (fun w=>shortLo (stationaryTaggedSlotOld hp w)) (fun w=>shortHi (stationaryTaggedSlotOld hp w))
          slotLo oldHome headerLast lo0 hi0 slot0 end0 mark0 bp0 bh0 ownsA ownsB writeA writeB ownA bLease
      let q := run (lane i) (texOriginalDirectSuffixSourceCfg loc) (bill i)
      have finish : R (clock (j+1))=texOriginalFailedDirectSerialCfg i q := by
        rw [show clock (j+1)=clock j+bill i from schedule i,append]
        rw [show R (clock j)=_ from embedded]
        exact texOriginalFailedDirectSerialActualLaneRun lane i (texOriginalDirectSuffixSourceCfg loc)
          (bill i) early (bill i) (Nat.le_refl _)
      rw [finish]
      refine ⟨?_,lastA.trans ha,lastB.trans hb,lastTape.trans ta,?_,?_,?_,?_,?_⟩
      · change (texOriginalFailedDirectLaneImage i q.state).val=nextMode (j+1)
        rw [show q.state=10 from Fin.ext done]
        unfold texOriginalFailedDirectLaneImage nextMode
        rw [ite_eq_left (by decide : (10:Fin 11).val=10)]
        split <;> rfl
      · intro l h t ht
        by_cases equal : l=i
        · subst l
          have measured := update t ht
          change word (q.tapeB (x.headB+Int.ofNat (center i-2*m+t))) i=
            E (stationaryTaggedSlotData hp (x.tapeA (x.headA+Int.ofNat t))) i at measured
          rw [show x.headB=c.headB from hb,show x.headA=c.headA from ha,show x.tapeA=c.tapeA from ta] at measured
          exact measured
        · have lt : l.val<j := by
            have neq : l.val≠j := fun e=>equal (Fin.ext e)
            omega
          exact (holdOthers l equal _).trans (staged l lt t ht)
      · intro l h z away
        by_cases equal : l=i
        · subst l
          have hw : q.tapeB z=x.tapeB z := outside z (fun t ht eq=>away t ht
            (eq.trans (congrArg (fun b=>b+Int.ofNat (center i-2*m+t)) hb)))
          exact (congrArg (fun w=>word w i) hw).trans (unvisited i (Nat.le_refl _) z)
        · have lt : l.val<j := by
            have neq : l.val≠j := fun e=>equal (Fin.ext e)
            omega
          exact (holdOthers l equal _).trans (ext l lt z away)
      · intro l h z
        have ne : l≠i := by
          intro eq
          subst l
          change j+1≤j at h
          omega
        exact (holdOthers l ne z).trans (unvisited l (by omega) z)
      · intro z
        exact (homeAfter z).trans (homeHeld z)
      · intro t h
        exact (headerAfter t h).trans (headerHeld t h)
  have final := inv k (Nat.le_refl _)
  have doneClock : clock k=total := by
    dsimp [clock,total]
    have cap : (List.ofFn bill).length≤k := by simp
    rw [List.take_of_length_le cap]
  rw [doneClock] at final
  obtain ⟨mode,ha,hb,ta,words,outside,_,hg,hdr⟩ := final
  exact ⟨mode.trans (ite_eq_right (Nat.lt_irrefl _)),ha,hb,ta,
    (fun j i hi=>words j j.isLt i hi),fun j z off=>outside j j.isLt z off,hg,hdr⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texOriginalActualCarrierFailedDirectStationaryOutput {p b h k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (kPos : 0<k)
    (gr : 0<r) (c : Configuration 6 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (Bp : Int) (s m L : Nat) (sPos : 0<s) (mPos : 0<m)
    (entry : c.state=5) (pose : c.headB=Bp+Int.ofNat s)
    (center : Fin k → Nat)
    (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (shortLo shortHi slotLo : Fin (2*(2*TexChildHeaderAlphabet h)) → Bool)
    (oldHome : Fin (UnitRulerB b) → Bool) (headerLast : Fin (TexOriginalSharedFrameB p b) → Bool)
    (loChart : ∀ i<m,shortLo (stationaryTaggedSlotOld hp (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp (c.tapeA (c.headA+Int.ofNat i))))=decide (i=0))
    (hiChart : ∀ i<m,shortHi (stationaryTaggedSlotOld hp (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp (c.tapeA (c.headA+Int.ofNat i))))=decide (i+1=m))
    (slotGuide : ∀ i<4*m+1,slotLo (stationaryTaggedSlotOld hp (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp (c.tapeA (c.headA+Int.ofNat i))))=
      decide (i=0))
    (endpoint : ∀ i<4*m+1,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i+1=4*m+1 then (1 : Fin 2) else 0))
    (marked : ∀ j i,i≤4*L→(texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (c.tapeB (c.headB+Int.ofNat i))) j).2=
      decide (i=center j))
    (protectedHome : ∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i)))))))=decide (i=0))
    (realHeader : ∀ i<s,headerLast (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i)))=decide (i+1=s))
    (ownsA ownsB writeA : Int → Prop)
    (aLease : ∀ i<4*m+1,ownsA (c.headA+Int.ofNat i) ∧ writeA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (writeStationary : ∀ j i,i<4*m+1 → writeA (c.headB+Int.ofNat (center j-2*m+i))) :
    let view := texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp
    let n := 4*m+1
    let home := fun w : Fin (TexOriginalSharedFrameB p b)=>oldHome (stationaryTaggedSlotOld hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))))
    let bill := fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let lane := fun j : Fin k=>texActualDirectSuffixThreePredicateLaneCycleTable
      (fun w=>(texSharedWindowLaneWord hp hd hh hr E w j).2)
      (fun x=>shortLo (stationaryTaggedSlotOld hp x)) (fun x=>shortHi (stationaryTaggedSlotOld hp x))
      (fun x=>slotLo (stationaryTaggedSlotOld hp x))
      (texOriginalSharedRetainedWriteTable (h:=2*(2*TexChildHeaderAlphabet h)) hp hd hh hr E j .right) home headerLast
    let seed := texOriginalFailedDirectSerialCfg (⟨0,kPos⟩ : Fin k) (texOriginalDirectSuffixSourceCfg c)
    let bank := texOriginalFixedGuidePlaneOldTable gr
      (texOriginalDirectAViewTable view (texOriginalFailedDirectSerialTable lane))
    let R := run bank seed
    let total := (List.ofFn bill).sum
    let out := R total
    let addr := fun (j : Fin k) i=>c.headB+Int.ofNat (center j-2*m+i)
    let word := fun w=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w)
    out.state.val=11*k ∧ out.headA=c.headA ∧ out.headB=c.headB ∧ out.tapeA=c.tapeA ∧
    (∀ j i,i<n → word (out.tapeB (addr j i)) j=
      E (stationaryTaggedSlotData hp (view (c.tapeA (c.headA+Int.ofNat i)))) j) ∧
    (∀ j z,(∀ i<n,z≠addr j i) → word (out.tapeB z) j=word (c.tapeB z) j) ∧
    (∀ z,home (stationarySlotOld gr (out.tapeB z))=home (stationarySlotOld gr (c.tapeB z))) ∧
    (∀ i<s,out.tapeB (Bp+Int.ofNat i)=c.tapeB (Bp+Int.ofNat i)) ∧
    ∀ t z,stationarySlotPayload gr ((R t).tapeB z)=stationarySlotPayload gr (c.tapeB z) := by
  intro view n home bill lane seed bank R total out addr word
  let rawCfg := texOriginalFixedGuidePlaneOldProject gr c
  let x := texOriginalDirectAViewConfiguration view rawCfg
  let rawSeed := texOriginalFailedDirectSerialCfg (⟨0,kPos⟩ : Fin k) (texOriginalDirectSuffixSourceCfg x)
  let Q := run (texOriginalFailedDirectSerialTable lane) rawSeed
  have endChart (i : Nat) (hi : i<n) :
      stationaryTaggedSlotLast (x.tapeA (x.headA+Int.ofNat i))=
      (if i+1=n then (1:Fin 2) else 0) :=
    (texOriginalLateDirectWritebackAViewFields hp (c.tapeA (c.headA+Int.ofNat i))).1.trans (endpoint i hi)
  obtain ⟨st,ha,hb,ta,copied,other,homeHeld,headerHeld⟩ :=
    texOriginalFailedDirectWholeSlotActuallyReturns hp hd hh hr E kPos x Bp s m L sPos mPos entry pose center
      left right shortLo shortHi slotLo oldHome headerLast loChart hiChart slotGuide endChart marked protectedHome
      realHeader ownsA ownsB writeA aLease bLease writeStationary
  have same (t : Nat) :
      texOriginalDirectAViewConfiguration view (texOriginalFixedGuidePlaneOldProject gr (R t))=Q t :=
    (congrArg (texOriginalDirectAViewConfiguration view)
      (texOriginalFixedGuidePlaneOldRun gr (texOriginalDirectAViewTable view (texOriginalFailedDirectSerialTable lane)) seed t).1).trans
      (texOriginalDirectAViewRun view (texOriginalFailedDirectSerialTable lane)
        (texOriginalFixedGuidePlaneOldProject gr seed) t)
  have sEq : out.state=(Q total).state := congrArg Configuration.state (same total)
  have aEq : out.headA=(Q total).headA := congrArg Configuration.headA (same total)
  have bEq : out.headB=(Q total).headB := congrArg Configuration.headB (same total)
  have aWord (z : Int) : view (out.tapeA z)=(Q total).tapeA z := congrArg (fun w=>w.tapeA z) (same total)
  have bWord (z : Int) : stationarySlotOld gr (out.tapeB z)=(Q total).tapeB z :=
    congrArg (fun w=>w.tapeB z) (same total)
  have guide (t : Nat) (z : Int) : stationarySlotPayload gr ((R t).tapeB z)=stationarySlotPayload gr (c.tapeB z) :=
    (texOriginalFixedGuidePlaneOldRun gr (texOriginalDirectAViewTable view (texOriginalFailedDirectSerialTable lane)) seed t).2 z
  refine ⟨(congrArg Fin.val sEq).trans st,aEq.trans ha,bEq.trans hb,?_,?_,?_,?_,?_,guide⟩
  · funext z
    apply view.injective
    exact (aWord z).trans (congrFun ta z)
  · intro j i hi
    change texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (out.tapeB (addr j i))) j=_
    rw [bWord]
    exact copied j i hi
  · intro j z apart
    change texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (out.tapeB z)) j=_
    rw [bWord]
    exact other j z apart
  · intro z
    rw [bWord]
    exact homeHeld z
  · intro i hi
    apply (texEpochActualSlotSplit gr).injective
    apply Prod.ext
    · exact (bWord _).trans (headerHeld i hi)
    · exact guide total _

end TwoTapes.Physical.Preparation
