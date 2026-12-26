module
public import WindowTexActualLaneGuideThreeReturnMaterial
public import WindowTexOriginalLateDirectActuallyClearsZeroHeader
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Author the genuine root return code zero in the already
reserved cell Bparent-1. Also clear its absent unary header token
and endpoint flags (the next first header growth reads this true
absence). The underlying data body and outer guide payload are
not touched. No initial stale flag hypothesis is used. -/
def texActualEpochRootCallerPutMaterial {b r : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r)
    (w : Fin (r*UnitRulerB (TexChildHeaderAlphabet b))) : Fin (r*UnitRulerB (TexChildHeaderAlphabet b)) :=
  let clean:=texOriginalLateDirectZeroHeaderPut hb hr gr w
  let raw:=stationarySlotOld gr clean
  stationarySlotWord (stationarySlotPayload gr clean) (unitRulerPack hr (unitRulerOld hr raw) (0:Fin 4))

theorem texActualEpochRootCallerPutFieldsMaterial {b r : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r)
    (w : Fin (r*UnitRulerB (TexChildHeaderAlphabet b))) :
    let out:=texActualEpochRootCallerPutMaterial hb hr gr w
    let H:=texChildHeaderPackedWriter hb
    let before:=unitRulerOld hr (stationarySlotOld gr w)
    let after:=unitRulerOld hr (stationarySlotOld gr out)
    texActualLaneGuideCallerCode gr out=0 ∧ H.token after=false ∧ H.first after=false ∧ H.last after=false ∧
    H.preserved after=H.preserved before ∧ stationarySlotPayload gr out=stationarySlotPayload gr w :=by
  intro out H before after
  let clean:=texOriginalLateDirectZeroHeaderPut hb hr gr w
  let raw:=stationarySlotOld gr clean
  have rawEq : stationarySlotOld gr out=unitRulerPack hr (unitRulerOld hr raw) (0:Fin 4) :=stationarySlotOld_word gr _ _
  have f:=unitRulerPackFields hr (unitRulerOld hr raw) (0:Fin 4)
  have afterEq : after=unitRulerOld hr raw :=by
    change unitRulerOld hr (stationarySlotOld gr out)=_
    rw [rawEq]
    exact f.1
  obtain ⟨zero,first,last,preserved,_caller,payload⟩:=texOriginalLateDirectZeroHeaderPutFields hb hr gr w
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold texActualLaneGuideCallerCode
    rw [rawEq]
    exact f.2
  · rw [afterEq]; exact zero
  · rw [afterEq]; exact first
  · rw [afterEq]; exact last
  · rw [afterEq]; exact preserved
  · exact (stationarySlotPayload_word gr _ _).trans payload

/-- Actual fixed three-mode root author, two local paid ticks;
the global bank terminal will take its own existing echo tick. -/
def texActualEpochRootCallerAuthorTableMaterial {a b r : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r) : Table 3 a (r*UnitRulerB (TexChildHeaderAlphabet b)) :=
  fun q x y=>if q=0 then ⟨1,x,y,.stay,.left⟩ else if q=1 then
    ⟨2,x,texActualEpochRootCallerPutMaterial hb hr gr y,.stay,.right⟩ else ⟨q,x,y,.stay,.stay⟩

theorem texActualEpochRootCallerAuthorMeasuredMaterial {a b r : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r)
    (c : Configuration 3 a (r*UnitRulerB (TexChildHeaderAlphabet b))) (entry : c.state=0)
    (ownsA ownsB writesB : Int → Prop)
    (park : ownsA c.headA) (home : ownsB c.headB) (left : ownsB (c.headB-1)) (grant : writesB (c.headB-1)) :
    let T:=texActualEpochRootCallerAuthorTableMaterial (a:=a) hb hr gr
    let R:=run T c
    let out:=R 2
    let z:=c.headB-1
    let H:=texChildHeaderPackedWriter hb
    TexEpochMeasuredBankCut T c 2 (2:Fin 3) ownsA ownsB ∧ out.headA=c.headA ∧ out.headB=c.headB ∧
    out.tapeA=c.tapeA ∧ texActualLaneGuideCallerCode gr (out.tapeB z)=0 ∧
    H.token (unitRulerOld hr (stationarySlotOld gr (out.tapeB z)))=false ∧
    (∀ w,w≠z → out.tapeB w=c.tapeB w) ∧
    (∀ w,H.preserved (unitRulerOld hr (stationarySlotOld gr (out.tapeB w)))=
      H.preserved (unitRulerOld hr (stationarySlotOld gr (c.tapeB w)))) ∧
    (∀ w,stationarySlotPayload gr (out.tapeB w)=stationarySlotPayload gr (c.tapeB w)) ∧
    ∀ w,¬writesB w → out.tapeB w=c.tapeB w :=by
  intro T R out z H
  let put:=texActualEpochRootCallerPutMaterial hb hr gr (c.tapeB z)
  let patched:=overwrite c.tapeB z put
  have echo {n : Nat} (w : Int → Fin n) (i : Int) : overwrite w i (w i)=w :=by
    funext j
    by_cases eq:j=i <;> simp [overwrite,eq]
  have one : R 1=⟨1,c.tapeA,c.tapeB,c.headA,z⟩ :=by
    change step T c=_
    have row : T c.state (c.tapeA c.headA) (c.tapeB c.headB)=⟨1,c.tapeA c.headA,c.tapeB c.headB,.stay,.left⟩ :=by rw [entry]; rfl
    unfold step
    rw [row]
    change (⟨1,overwrite c.tapeA c.headA (c.tapeA c.headA),overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+0,c.headB+(-1)⟩ : Configuration 3 a (r*UnitRulerB (TexChildHeaderAlphabet b)))=_
    rw [echo,echo,Int.add_zero,←Int.sub_eq_add_neg]
  have two : R 2=⟨2,c.tapeA,patched,c.headA,c.headB⟩ :=by
    change step T (R 1)=_
    rw [one]
    have row : T (1:Fin 3) (c.tapeA c.headA) (c.tapeB z)=⟨2,c.tapeA c.headA,put,.stay,.right⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨2,overwrite c.tapeA c.headA (c.tapeA c.headA),patched,c.headA+0,z+1⟩ : Configuration 3 a (r*UnitRulerB (TexChildHeaderAlphabet b)))=_
    have homeDate : z+1=c.headB :=by dsimp [z]; omega
    rw [echo,Int.add_zero,homeDate]
  have oneRaw : run T c 1=⟨1,c.tapeA,c.tapeB,c.headA,z⟩ :=one
  have twoRaw : run T c 2=⟨2,c.tapeA,patched,c.headA,c.headB⟩ :=two
  have outEq : out=⟨2,c.tapeA,patched,c.headA,c.headB⟩ :=two
  have written : patched z=put :=ite_eq_left rfl
  have f:=texActualEpochRootCallerPutFieldsMaterial hb hr gr (c.tapeB z)
  have outside (w : Int) (away : w≠z) : patched w=c.tapeB w :=ite_eq_right away
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    rcases (show t=0∨t=1 by omega) with rfl|rfl
    · change c.state≠2
      rw [entry]
      decide
    · rw [oneRaw]
      change (1:Fin 3)≠2
      decide
  · rw [twoRaw]
  · intro t ht
    rcases (show t=0∨t=1∨t=2 by omega) with rfl|rfl|rfl
    · exact ⟨park,home⟩
    · rw [oneRaw]; exact ⟨park,left⟩
    · rw [twoRaw]; exact ⟨park,home⟩
  · rw [outEq]
  · rw [outEq]
  · rw [outEq]
  · rw [outEq]
    change texActualLaneGuideCallerCode gr (patched z)=0
    rw [written]
    exact f.1
  · rw [outEq]
    change H.token (unitRulerOld hr (stationarySlotOld gr (patched z)))=false
    rw [written]
    exact f.2.1
  · intro w away
    rw [outEq]
    exact outside w away
  · intro w
    rw [outEq]
    change H.preserved (unitRulerOld hr (stationarySlotOld gr (patched w)))=_
    by_cases same:w=z
    · subst w
      rw [written]
      exact f.2.2.2.2.1
    · rw [outside w same]
  · intro w
    rw [outEq]
    change stationarySlotPayload gr (patched w)=_
    by_cases same:w=z
    · subst w
      rw [written]
      exact f.2.2.2.2.2
    · rw [outside w same]
  · intro w noWrite
    rw [outEq]
    exact outside w (fun eq=>noWrite (eq.symm ▸ grant))

end TwoTapes.Physical.Preparation
