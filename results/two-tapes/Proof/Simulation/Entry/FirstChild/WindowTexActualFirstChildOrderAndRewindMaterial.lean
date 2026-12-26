module
public import WindowTexWindowActualFirstChildMarkOrder
public import WindowUnaryRulerAlternation
public import WindowUnarySignedRulerDrive
public import WindowTexActualMovingPadTwoTerminalsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem texActualFirstOrderRunAddMaterial {n a b : Nat} (T : Table n a b) (c : Configuration n a b) (m s : Nat) :
    run T c (m+s)=run T (run T c m) s := by
  induction s with
  | zero=>rfl
  | succ i ih=>
    change step T (run T c (m+i))=step T (run T (run T c m) i)
    rw [ih]

/-- Literal original mark-order controller on the physical carrier.
If the returned mark is right of entry, the old positive output
mode executes a real leftward B seek to the saved entering mark.
For the negative and zero cases the comparator already stops at
the entering mark. All three terminal modes are distinct; the
positive winding mode is not confused with terminal completion. -/
def texActualFirstChildMarkOrderAndRewindTableMaterial {a b : Nat}
    (enter returned : Fin b→Bool) : Table 7 a b :=
  let order := texWindowFirstChildMarkOrderRows (a:=a) enter returned
  let seek := rulerSwapTable (signedRulerDriveTable (b:=a) enter .left .stay false)
  fun q x y=>
    if h : q.val<3 then
      let u:=order ⟨q.val,by omega⟩ x y
      ⟨⟨u.state.val,by have z:=u.state.isLt; omega⟩,u.writeA,u.writeB,u.moveA,u.moveB⟩
    else if q=4 then
      let u:=seek 0 x y
      ⟨if u.state=0 then 4 else 6,u.writeA,u.writeB,u.moveA,u.moveB⟩
    else ⟨q,x,y,.stay,.stay⟩

def texActualFirstChildOrderedTerminalMaterial (p q : Nat) : Fin 7 :=
  if p=q then 3 else if p<q then 6 else 5

/-- The genuine first-child order + entering reanchor, on the same
finite physical table and unchanged tapes. Ghost indices p,q
only describe the actual measured marks. A never moves, and
each actual B visit has an explicit lease. -/
theorem texActualFirstChildOrderAndRewindMaterial {a b : Nat}
    (enter returned : Fin b→Bool) (c : Configuration 7 a b)
    (S : Int) (p q : Nat) (entry : c.state=0) (atLow : c.headB=S)
    (chart : ∀ j≤max p q,let y:=c.tapeB (S+Int.ofNat j)
      enter y=decide (j=p) ∧ returned y=decide (j=q))
    (ownsA ownsB : Int→Prop) (aRead : ownsA c.headA)
    (bRead : ∀ j≤max p q,ownsB (S+Int.ofNat j)) :
    let T := texActualFirstChildMarkOrderAndRewindTableMaterial (a:=a) enter returned
    let pre := max p q+1
    let paid := pre+(if p<q then q-p+1 else 0)
    let R:=run T c
    (∀ t<paid,(R t).state≠texActualFirstChildOrderedTerminalMaterial p q) ∧
    (∀ t<paid,(R t).state.val<3 ∨ (R t).state=4) ∧
    R paid=⟨texActualFirstChildOrderedTerminalMaterial p q,c.tapeA,c.tapeB,c.headA,S+Int.ofNat p⟩ ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro T pre paid R
  let order:=texWindowFirstChildMarkOrderRows (a:=a) enter returned
  let seekA:=signedRulerDriveTable (b:=a) enter .left .stay false
  let seek:=rulerSwapTable seekA
  let start : Configuration 6 a b:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
  let lift:=fun (v : Configuration 6 a b)=>
    (⟨⟨v.state.val,by have cap:=v.state.isLt; omega⟩,v.tapeA,v.tapeB,v.headA,v.headB⟩ : Configuration 7 a b)
  obtain ⟨done,early,visits⟩:=texWindowActuallyScansFirstChildMarkOrder enter returned
    start S p q rfl atLow chart ownsA ownsB aRead bRead
  have initial : lift start=c := by
    change (⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩ : Configuration 7 a b)=c
    rw [←entry]
  have before (t : Nat) (ht : t≤pre) : R t=lift (run order start t) := by
    induction t with
    | zero => exact initial.symm
    | succ t ih =>
      have live : t<pre := by omega
      change step T (R t)=lift (step order (run order start t))
      rw [ih live.le]
      let x:=run order start t
      have cap : x.state.val<3 := early t live
      change step T (lift x)=lift (step order x)
      unfold step T texActualFirstChildMarkOrderAndRewindTableMaterial lift
      dsimp only
      rw [dite_eq_left cap]
  have terminalLarge : 3≤(texActualFirstChildOrderedTerminalMaterial p q).val := by
    unfold texActualFirstChildOrderedTerminalMaterial
    split
    · decide
    · split <;> decide
  have beforeNot (t : Nat) (ht : t<pre) :
      (R t).state≠texActualFirstChildOrderedTerminalMaterial p q := by
    intro bad
    rw [before t ht.le] at bad
    have cap : (run order start t).state.val<3 := early t ht
    have eq:=congrArg Fin.val bad
    change (run order start t).state.val=(texActualFirstChildOrderedTerminalMaterial p q).val at eq
    omega
  have beforeOwn (t : Nat) (ht : t≤pre) : ownsA (R t).headA ∧ ownsB (R t).headB := by
    rw [before t ht]
    exact visits t ht
  by_cases pos : p<q
  · have ne : p≠q := Nat.ne_of_lt pos
    have atRight : R pre=⟨4,c.tapeA,c.tapeB,c.headA,S+Int.ofNat q⟩ := by
      rw [before pre (Nat.le_refl _),done]
      simp [lift,start,texWindowFirstChildMarkOrderCode,ne,pos,Nat.max_eq_right pos.le]
      rfl
    let back : Configuration 2 b a:=⟨0,c.tapeB,c.tapeA,S+Int.ofNat q,c.headA⟩
    let u:=q-p+1
    have up : 0<u := by dsimp [u]; omega
    have address (i : Nat) (hi : i<u) :
        signedRulerAddress back.headA .left i=S+Int.ofNat (q-i) := by
      have small : i≤q := by dsimp [u] at hi; omega
      change signedRulerAddress (S+Int.ofNat q) .left i=_
      simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul,Int.ofNat_eq_natCast,Int.natCast_sub small]
      omega
    have marks (i : Nat) (hi : i<u) :
        enter (back.tapeA (signedRulerAddress back.headA .left i))=decide (i+1=u) := by
      rw [address i hi]
      change enter (c.tapeB (S+Int.ofNat (q-i)))=_
      have chart' := (chart (q-i) (by omega)).1
      exact chart'.trans (decide_eq_decide.mpr (by dsimp [u] at hi ⊢; omega))
    have aLease (i : Nat) (hi : i<u) : ownsB (signedRulerAddress back.headA .left i) := by
      rw [address i hi]
      exact bRead _ (by omega)
    have bLease (i : Nat) (_ : i≤(if false then u else u-1)) :
        ownsA (signedRulerAddress back.headB .stay i) := by
      simpa [back,signedRulerAddress,Motion.delta] using aRead
    obtain ⟨live,finish,own⟩:=signedRulerDriveRun enter .left .stay false back u up rfl marks
      ownsB ownsA aLease bLease
    let seed:=rulerSwapCfg back
    let embed:=fun (v : Configuration 2 a b)=>
      (⟨if v.state=0 then 4 else 6,v.tapeA,v.tapeB,v.headA,v.headB⟩ : Configuration 7 a b)
    have coupled (i : Nat) : run seek seed i=rulerSwapCfg (run seekA back i) := rulerSwapRun seekA back i
    have turn : R pre=embed seed := by rw [atRight]; rfl
    have seekRow (x : Fin a) (y : Fin b) : let u:=seek 0 x y
        T 4 x y=⟨if u.state=0 then 4 else 6,u.writeA,u.writeB,u.moveA,u.moveB⟩ := by rfl
    let seekMode:=fun q : Fin 2=>(if q=0 then (4:Fin 7) else 6)
    have rows (q : Fin 2) (hq : q=0) (x : Fin a) (y : Fin b) :
        let row:=seek q x y
        T (seekMode q) x y=⟨seekMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
      subst q
      exact seekRow x y
    have seekLive (i : Nat) (hi : i<u) : (run seek seed i).state=0 := by
      rw [coupled i,live i hi]
      rfl
    have phase (i : Nat) (hi : i≤u) : R (pre+i)=embed (run seek seed i) := by
      change run T c (pre+i)=_
      rw [texActualFirstOrderRunAddMaterial T c pre i]
      change run T (R pre) i=_
      rw [turn]
      exact texActualMovingMappedBankReplayMaterial seek T seekMode (fun q=>q=0) rows seed u seekLive i hi
    have cost : paid=pre+u := by simp [paid,u,pos]
    have mode : texActualFirstChildOrderedTerminalMaterial p q=6 := by simp [texActualFirstChildOrderedTerminalMaterial,ne,pos]
    have endPose : R paid=⟨6,c.tapeA,c.tapeB,c.headA,S+Int.ofNat p⟩ := by
      rw [cost,phase u (Nat.le_refl _),coupled u,finish]
      have idx : u-1=q-p := by dsimp [u]
      have eq : signedRulerAddress (S+Int.ofNat q) .left (u-1)=S+Int.ofNat p := by
        rw [idx]
        simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul,Int.ofNat_eq_natCast,Int.natCast_sub pos.le]
        omega
      change (⟨6,c.tapeA,c.tapeB,signedRulerAddress c.headA .stay (u-1),
        signedRulerAddress (S+Int.ofNat q) .left (u-1)⟩ : Configuration 7 a b)=_
      rw [eq]
      simp [signedRulerAddress,Motion.delta]
    refine ⟨?_,?_,by rw [mode,endPose],?_⟩
    · intro t ht
      by_cases earlyT : t<pre
      · exact beforeNot t earlyT
      · have localT : t-pre<u := by omega
        have compose : t=pre+(t-pre) := by omega
        rw [compose,phase _ localT.le,coupled _,live _ localT,mode]
        change (4:Fin 7)≠6
        decide
    · intro t ht
      by_cases earlyT : t<pre
      · left
        rw [before t earlyT.le]
        exact early t earlyT
      · right
        have localT : t-pre<u := by omega
        have compose : t=pre+(t-pre) := by omega
        rw [compose,phase _ localT.le,coupled _,live _ localT]
        rfl
    · intro t ht
      by_cases b : t≤pre
      · exact beforeOwn t b
      · have localT : t-pre≤u := by omega
        have compose : t=pre+(t-pre) := by omega
        rw [compose,phase _ localT,coupled _]
        exact ⟨(own _ localT).2,(own _ localT).1⟩
  · have ge : q≤p := by omega
    have cost : paid=pre := by simp [paid,pos]
    have endPose : R paid=⟨texActualFirstChildOrderedTerminalMaterial p q,c.tapeA,c.tapeB,c.headA,S+Int.ofNat p⟩ := by
      rw [cost,before pre (Nat.le_refl _),done]
      by_cases eq : p=q
      · simp [lift,start,texActualFirstChildOrderedTerminalMaterial,texWindowFirstChildMarkOrderCode,eq]
        rfl
      · simp [lift,start,texActualFirstChildOrderedTerminalMaterial,texWindowFirstChildMarkOrderCode,eq,pos,Nat.max_eq_left ge]
        rfl
    refine ⟨?_,?_,endPose,?_⟩
    · intro t ht; exact beforeNot t (by omega)
    · intro t ht
      have preT : t<pre := by omega
      left
      rw [before t preT.le]
      exact early t preT
    · intro t ht; exact beforeOwn t (by omega)

end TwoTapes.Physical.Preparation
