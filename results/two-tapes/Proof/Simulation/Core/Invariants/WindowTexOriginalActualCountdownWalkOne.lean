module
public import WindowTexOriginalActualCountdownDecrement
public import WindowTexOriginalActualActiveStageFindsNear
public import WindowTexActualMovingPadTwoTerminalsMaterial
public import WindowTexActualSuccessShiftPrimitiveRows
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Fixed countdown processor. Actual positive decrement mode4
pays a single physical left departure and scans the previous
slot's true low marker. Actual zero overflow mode5 stops.
The same selected scratch counter is reused across all slots. -/
def texOriginalActualCountdownWalkTable {a b raw : Nat} (G : TexSlotCounterLens b raw) (low : Fin a→Bool) : Table 7 a b :=
  fun q x y=>
    if q=4 then ⟨6,x,y,.left,.stay⟩
    else if q=6 then ⟨if low x then 0 else 6,x,y,if low x then .stay else .left,.stay⟩
    else if live:q.val<6 then
      let row:=texSlotCounterAdvanceTable (texOriginalActualCountdownComplementLens G) ⟨q.val,live⟩ x y
      ⟨phaseSpliceOldMode 1 row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalActualCountdownWalkReplay {a b raw : Nat}
    (G : TexSlotCounterLens b raw) (low : Fin a→Bool) (c : Configuration 6 a b) (paid : Nat)
    (proper : ∀ t<paid,(run (texSlotCounterAdvanceTable (texOriginalActualCountdownComplementLens G)) c t).state≠4) :
    let old:=texSlotCounterAdvanceTable (texOriginalActualCountdownComplementLens G)
    let T:=texOriginalActualCountdownWalkTable G low
    ∀ t≤paid,run T (phaseSpliceOldCfg 1 c) t=phaseSpliceOldCfg 1 (run old c t) := by
  intro old T t ht
  induction t with
  | zero=>rfl
  | succ t ih =>
    rw [show run T (phaseSpliceOldCfg 1 c) (t+1)=step T (run T (phaseSpliceOldCfg 1 c) t) from rfl,ih (by omega)]
    let v:=run old c t
    have away:(phaseSpliceOldMode 1 v.state : Fin 7)≠4:=by
      intro eq
      have eqv := congrArg (fun x : Fin 7=>x.val) eq
      change v.state.val=4 at eqv
      exact proper t (by omega) (Fin.ext eqv)
    have away6:(phaseSpliceOldMode 1 v.state : Fin 7)≠6:=by
      intro eq
      have eqv := congrArg (fun x : Fin 7=>x.val) eq
      change v.state.val=6 at eqv
      exact (Nat.ne_of_lt v.state.isLt) eqv
    have inside:(phaseSpliceOldMode 1 v.state : Fin 7).val<6:=v.state.isLt
    have index:(⟨(phaseSpliceOldMode 1 v.state : Fin 7).val,inside⟩:Fin 6)=v.state:=Fin.ext rfl
    change step T (phaseSpliceOldCfg 1 v)=phaseSpliceOldCfg 1 (step old v)
    unfold step T texOriginalActualCountdownWalkTable phaseSpliceOldCfg
    dsimp only
    rw [ite_eq_right away,ite_eq_right away6,dite_eq_left inside]
    dsimp only; rw [index]

/-- One positive actual countdown decrement and one full measured
leftward slot walk. The previous slot-low is read from the
genuinely allocated/repainted chart, not computed by a control
counter. Original normalized B word is held throughout. -/
theorem texOriginalActualCountdownWalkOne {a b raw : Nat}
    (G : TexSlotCounterLens b raw) (low : Fin a→Bool) (c : Configuration 6 a b) (entry : c.state=0)
    (u j width : Nat) (up : 0<u) (jp : 0<j) (wp : 0<width)
    (index : texSlotCounterValue u (fun i=>G.digit (c.tapeB (c.headB+Int.ofNat i)))=j)
    (chart : ∀ i<u,let w:=c.tapeB (c.headB+Int.ofNat i); G.lo w=decide (i=0)∧G.hi w=decide (i+1=u))
    (leftChart : ∀ i≤width,0<i→low (c.tapeA (c.headA-Int.ofNat i))=decide (i=width))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i<u,ownsB (c.headB+Int.ofNat i)∧writesB (c.headB+Int.ofNat i))
    (leaseA : ∀ i≤width,ownsA (c.headA-Int.ofNat i)) :
    let _old:=texSlotCounterAdvanceTable (a:=a) (texOriginalActualCountdownComplementLens G)
    let T:=texOriginalActualCountdownWalkTable G low
    let R:=run T (phaseSpliceOldCfg 1 c)
    let paid:=2*u+1+width
    let y:=R paid
    (∀ t<paid,(R t).state≠(5:Fin 7)) ∧ y.state=0 ∧
    y.headA=c.headA-Int.ofNat width ∧ y.headB=c.headB ∧ y.tapeA=c.tapeA ∧
    texSlotCounterValue u (fun i=>G.digit (y.tapeB (c.headB+Int.ofNat i)))=j-1 ∧
    (∀ i<u,let w:=y.tapeB (c.headB+Int.ofNat i); G.lo w=decide (i=0)∧G.hi w=decide (i+1=u)) ∧
    (∀ z,G.oldWord (y.tapeB z)=G.oldWord (c.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠c.headB+Int.ofNat i)→y.tapeB z=c.tapeB z) ∧
    (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) := by
  intro old T R paid y
  obtain ⟨early,mode,aa,bb,ta,dec,marks,keep,off,visit⟩:=
    texOriginalActualCountdownDecrement G c entry u j up index chart ownsA ownsB writesB park lease
  let counted:=run old c (2*u)
  have countedMode:counted.state=4:=mode.trans (ite_eq_right (Nat.ne_of_gt jp))
  have prefReplay : ∀ t≤2*u,R t=phaseSpliceOldCfg 1 (run old c t) :=
    texOriginalActualCountdownWalkReplay G low c (2*u) (fun t ht=>(early t ht).1)
  let leftSeed : Configuration 2 a b:=⟨0,counted.tapeA,counted.tapeB,c.headA-1,c.headB⟩
  let lift:=fun x : Configuration 2 a b => (⟨if x.state=1 then (0:Fin 7) else 6,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration 7 a b)
  have echo {n : Nat} (w : Int→Fin n) (z : Int):overwrite w z (w z)=w:=by funext i; by_cases eq:i=z <;> simp [overwrite,eq]
  have depart:R (2*u+1)=lift leftSeed:=by
    change step T (R (2*u))=_
    rw [prefReplay _ le_rfl]
    change step T (phaseSpliceOldCfg 1 counted)=_
    have startCfg : phaseSpliceOldCfg 1 counted=(⟨4,counted.tapeA,counted.tapeB,counted.headA,counted.headB⟩ : Configuration 7 a b) := by
      change (⟨phaseSpliceOldMode 1 counted.state,counted.tapeA,counted.tapeB,counted.headA,counted.headB⟩ : Configuration 7 a b)=_
      rw [countedMode]
      rfl
    rw [startCfg]
    unfold step
    dsimp only [T,texOriginalActualCountdownWalkTable]
    rw [ite_eq_left rfl,echo,echo]
    have aHead : counted.headA=c.headA := aa
    have bHead : counted.headB=c.headB := bb
    rw [aHead,bHead]
    change (⟨6,counted.tapeA,counted.tapeB,c.headA+(-1),c.headB+0⟩ : Configuration 7 a b)=
      ⟨6,counted.tapeA,counted.tapeB,c.headA-1,c.headB⟩
    rw [Int.add_zero]
    rfl
  let seek:=signedRulerDriveTable (b:=b) low .left .stay false
  have addr(i : Nat)(_hi:i<width):signedRulerAddress leftSeed.headA .left i=c.headA-Int.ofNat (i+1):=by
    have cast : Int.ofNat (i+1)=Int.ofNat i+1 := (Int.ofNat_add_ofNat _ _).symm
    change c.headA-1+(-1)*Int.ofNat i=c.headA-Int.ofNat (i+1)
    rw [cast,Int.neg_mul,Int.one_mul]
    omega
  have seen(i : Nat)(hi:i<width):low (leftSeed.tapeA (signedRulerAddress leftSeed.headA .left i))=decide (i+1=width):=by
    rw [addr i hi]
    change low (counted.tapeA _)=_
    rw [ta]
    exact leftChart _ (by omega) (Nat.succ_pos _)
  have sought:=texOriginalActualStageASeek low .left leftSeed rfl width wp seen ownsA ownsB
    (by change ownsB c.headB; simpa using (lease 0 up).1)
    (fun i hi=>by rw [addr i hi]; exact leaseA _ (by omega))
  have endA:signedRulerAddress leftSeed.headA .left (width-1)=c.headA-Int.ofNat width:=by rw [addr _ (by omega),show width-1+1=width by omega]
  have seekRow(q : Fin 2)(hq:q=0)(x : Fin a)(z : Fin b):
      let r:=seek q x z
      T (if q=1 then 0 else 6) x z=⟨if r.state=1 then 0 else 6,r.writeA,r.writeB,r.moveA,r.moveB⟩:=by
    subst q
    intro r
    dsimp [r,seek,T,texOriginalActualCountdownWalkTable,signedRulerDriveTable]
    by_cases h:low x <;> simp [h]
  have live(t : Nat)(ht:t<width):(run seek leftSeed t).state=0:=by
    have early:=sought.1 t ht
    have lim:=(run seek leftSeed t).state.isLt
    apply Fin.ext
    have ne:(run seek leftSeed t).state.val≠1:=fun e=>early (Fin.ext e)
    omega
  have rear:=texActualMovingMappedBankReplayMaterial seek T (fun q=>if q=1 then (0:Fin 7) else 6) (fun q=>q=0)
    seekRow leftSeed width live
  have tail(t : Nat)(ht:t≤width):R (2*u+1+t)=lift (run seek leftSeed t):=by
    have addRun : ∀ s : Nat,R (2*u+1+s)=run T (R (2*u+1)) s := by
      intro s
      induction s with
      | zero=>rfl
      | succ s ih=>
        change step T (R (2*u+1+s))=step T (run T (R (2*u+1)) s)
        rw [ih]
    rw [addRun,depart]
    exact rear t ht
  have final:y=⟨0,counted.tapeA,counted.tapeB,c.headA-Int.ofNat width,c.headB⟩:=by
    rw [show y=R (2*u+1+width) from rfl,tail _ le_rfl,sought.2.1,endA]
    rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    by_cases before:t≤2*u
    · rw [prefReplay t before]
      intro eq
      by_cases endT:t=2*u
      · subst t
        have e : counted.state.val=5 := congrArg (fun x : Fin 7=>x.val) eq
        rw [countedMode] at e
        exact (by decide : (4:Nat)≠5) e
      · have e : (run old c t).state.val=5 := congrArg (fun x : Fin 7=>x.val) eq
        exact (early t (by omega)).2 (Fin.ext e)
    · have time:t=2*u+1+(t-(2*u+1)):=by omega
      rw [time,tail _ (by dsimp [paid] at ht; omega)]
      change (if (run seek leftSeed (t-(2*u+1))).state=1 then (0:Fin 7) else 6)≠5
      split <;> decide
  · rw [final]
  · rw [final]
  · rw [final]
  · rw [final]; exact ta
  · rw [final]; exact dec jp
  · intro i hi; rw [final]; exact marks i hi
  · intro z; rw [final]; exact keep _ le_rfl z
  · intro z away; rw [final]; exact off _ le_rfl z away
  · intro t ht
    by_cases before:t≤2*u
    · rw [prefReplay t before]; exact visit t before
    · have time:t=2*u+1+(t-(2*u+1)):=by omega
      rw [time,tail _ (by dsimp [paid] at ht; omega)]
      exact sought.2.2 _ (by dsimp [paid] at ht; omega)

end TwoTapes.Physical.Preparation
