module
public import WindowTexActualFirstChildOrderTemplateRowsMaterial
public import WindowTexActualFirstChildReturnedArcMaterial
public import WindowTexActualMovingPadTwoTerminalsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem texActualFirstChildOrderTemplateRunAddMaterial {n a b : Nat} (T : Table n a b) (c : Configuration n a b) (m s : Nat) :
    run T c (m+s)=run T (run T c m) s := by
  induction s with
  | zero=>rfl
  | succ i ih=>
    change step T (run T c (m+i))=step T (run T (run T c m) i)
    rw [ih]

/-- Actual original comparator followed immediately by the actual
signed template author. Both phases run on one literal thirteen
mode table and unchanged B. A is updated by the real supplied
template lens. All three physical terminal modes are excluded
before the exact paid stop. -/
theorem texActualFirstChildOrderTemplateMeasuredMaterial {a b raw : Nat}
    (F : TexWindowDisplacementTemplateLens a raw) (enter returned : Fin b→Bool)
    (c : Configuration 13 a b) (S : Int) (p q m used : Nat)
    (mp : 0<m) (fit : used≤m) (entry : c.state=0) (atLow : c.headB=S)
    (length : used=if q<p then p-q else q-p)
    (markChart : ∀ j≤max p q,let y:=c.tapeB (S+Int.ofNat j)
      enter y=decide (j=p) ∧ returned y=decide (j=q))
    (endA : ∀ i<m,F.cap (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=m))
    (ownsA ownsB writes : Int→Prop)
    (readA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (readB : ∀ j≤max p q,ownsB (S+Int.ofNat j))
    (grant : ∀ i<m,writes (c.headA+Int.ofNat i)) :
    let T:=texActualFirstChildOrderTemplateTableMaterial F enter returned
    let pre:=max p q+1+(if p<q then q-p+1 else 0)
    let paid:=pre+m
    let code:=texActualFirstChildOrderedTerminalMaterial p q
    let R:=run T c
    let out:=R paid
    (∀ t<paid,(R t).state≠8 ∧ (R t).state≠10 ∧ (R t).state≠12) ∧
    out.state=texActualFirstChildTemplateModeMaterial code 2 ∧
    out.headA=c.headA+Int.ofNat (m-1) ∧ out.headB=S+Int.ofNat q ∧ out.tapeB=c.tapeB ∧
    (∀ i<m,let w:=out.tapeA (c.headA+Int.ofNat i)
      F.pref w=decide (i<used) ∧ F.cap w=decide (i+1=m) ∧ F.keep w=F.keep (c.tapeA (c.headA+Int.ofNat i))) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ z,out.tapeA z≠c.tapeA z → writes z) := by
  intro T pre paid code R out
  let order:=texActualFirstChildMarkOrderAndRewindTableMaterial (a:=a) enter returned
  let orderSeed : Configuration 7 a b:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
  let firstMode:=fun q : Fin 7=>(⟨q.val,by have h:=q.isLt; omega⟩ : Fin 13)
  let orderEmbed:=fun v : Configuration 7 a b=>
    (⟨firstMode v.state,v.tapeA,v.tapeB,v.headA,v.headB⟩ : Configuration 13 a b)
  have park : ownsA c.headA := by
    have h:=readA 0 mp
    simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using h
  obtain ⟨_first,range,stop,visits⟩:=texActualFirstChildOrderAndRewindMaterial enter returned orderSeed S p q
    rfl atLow markChart ownsA ownsB park readB
  have orderInitial : orderEmbed orderSeed=c := by
    change (⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩ : Configuration 13 a b)=c
    rw [←entry]
  have orderPhase (i : Nat) (hi : i≤pre) : R i=orderEmbed (run order orderSeed i) := by
    calc
      R i=run T (orderEmbed orderSeed) i := congrArg (fun x=>run T x i) orderInitial.symm
      _=orderEmbed (run order orderSeed i) :=
        texActualMovingMappedBankReplayMaterial order T firstMode (fun q=>q.val<3 ∨ q=4)
          (fun q h x y=>texActualFirstChildOrderTemplateOrderRowMaterial F enter returned q h x y)
          orderSeed pre range i hi
  have valid : code=3 ∨ code=6 ∨ code=5 := by
    unfold code texActualFirstChildOrderedTerminalMaterial
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  let reverse:=decide (q<p)
  have dir : decide (code=5)=reverse := by
    by_cases same : p=q
    · subst q
      simp [code,reverse,texActualFirstChildOrderedTerminalMaterial]
    · by_cases pos : p<q
      · have no : ¬q<p := by omega
        simp [code,reverse,texActualFirstChildOrderedTerminalMaterial,same,pos,no]
      · have neg : q<p := by omega
        simp [code,reverse,texActualFirstChildOrderedTerminalMaterial,same,pos,neg]
  obtain ⟨arc,lease,returnedPose⟩:=texActualFirstChildReturnedArcChartMaterial returned c.tapeB S p q used length (fun j hj=>(markChart j hj).2) ownsB readB
  let authorSeed : Configuration 3 a b:=⟨0,c.tapeA,c.tapeB,c.headA,S+Int.ofNat p⟩
  let author:=texWindowDisplacementTemplateRows F returned reverse
  let authorMode:=texActualFirstChildTemplateModeMaterial code
  let authorEmbed:=fun v : Configuration 3 a b=>
    (⟨authorMode v.state,v.tapeA,v.tapeB,v.headA,v.headB⟩ : Configuration 13 a b)
  obtain ⟨aStop,aEarly,aHead,bHead,bHeld,ink,aVisit,aGrant⟩:=
    texWindowActuallyAuthorsObservedDisplacementTemplate F returned reverse authorSeed c.headA (S+Int.ofNat p)
      m used mp fit rfl rfl rfl endA arc ownsA ownsB writes readA lease grant
  have actualStop : run order orderSeed pre=⟨code,c.tapeA,c.tapeB,c.headA,S+Int.ofNat p⟩ := stop
  have switch : R pre=authorEmbed authorSeed := by
    calc
      R pre=orderEmbed (run order orderSeed pre):=orderPhase pre le_rfl
      _=orderEmbed ⟨code,c.tapeA,c.tapeB,c.headA,S+Int.ofNat p⟩:=congrArg orderEmbed actualStop
      _=authorEmbed authorSeed:=rfl
  have authorRow (q : Fin 3) (_ : True) (x : Fin a) (w : Fin b) :
      let row:=author q x w
      T (authorMode q) x w=⟨authorMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    have row:=texActualFirstChildOrderTemplateAuthorRowMaterial F enter returned code valid q x w
    simpa only [dir] using row
  have authorPhase (i : Nat) (hi : i≤m) : R (pre+i)=authorEmbed (run author authorSeed i) := by
    change run T c (pre+i)=_
    rw [texActualFirstChildOrderTemplateRunAddMaterial T c pre i]
    change run T (R pre) i=_
    rw [switch]
    exact texActualMovingMappedBankReplayMaterial author T authorMode (fun _=>True) authorRow authorSeed m
      (fun _ _=>True.intro) i hi
  have endPose : out=authorEmbed (run author authorSeed m) := authorPhase m le_rfl
  have liveModes (r : Fin 3) (ne : r≠2) :
      authorMode r≠8 ∧ authorMode r≠10 ∧ authorMode r≠12 := by
    have vals : r.val=0 ∨ r.val=1 := by
      have h:=r.isLt
      by_contra no
      have val : r.val=2 := by omega
      exact ne (Fin.ext val)
    have cases : r=0∨r=1 := vals.elim (fun h=>Or.inl (Fin.ext h)) (fun h=>Or.inr (Fin.ext h))
    rcases valid with h|h|h <;> rcases cases with v|v <;> subst r <;>
      simp [authorMode,texActualFirstChildTemplateModeMaterial,h] <;> decide
  have allEarly (t : Nat) (ht : t<paid) : (R t).state≠8 ∧ (R t).state≠10 ∧ (R t).state≠12 := by
    by_cases prior : t<pre
    · rw [orderPhase t prior.le]
      have lt : (orderEmbed (run order orderSeed t)).state.val<7 := (run order orderSeed t).state.isLt
      refine ⟨?_,?_,?_⟩
      · intro bad
        rw [bad] at lt
        exact (by decide : ¬ (8:Fin 13).val<7) lt
      · intro bad
        rw [bad] at lt
        exact (by decide : ¬ (10:Fin 13).val<7) lt
      · intro bad
        rw [bad] at lt
        exact (by decide : ¬ (12:Fin 13).val<7) lt
    · have localT : t-pre<m := by omega
      have sum : t=pre+(t-pre) := by omega
      rw [sum,authorPhase _ localT.le]
      exact liveModes _ (aEarly _ localT)
  refine ⟨allEarly,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [endPose]
    change authorMode (run author authorSeed m).state=authorMode 2
    rw [aStop]
  · rw [endPose]
    exact aHead
  · rw [endPose]
    exact bHead.trans returnedPose
  · rw [endPose]
    exact bHeld
  · intro i hi
    rw [endPose]
    exact ink i hi
  · intro t ht
    by_cases prior : t≤pre
    · rw [orderPhase _ prior]
      exact visits t prior
    · have localT : t-pre≤m := by omega
      have sum : t=pre+(t-pre) := by omega
      rw [sum,authorPhase _ localT]
      exact aVisit _ localT
  · intro z diff
    rw [endPose] at diff
    exact aGrant z diff

end TwoTapes.Physical.Preparation
