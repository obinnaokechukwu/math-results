module
public import WindowTexOriginalRetainedActualSlot1AndRightGuide
public import WindowPhysicalUnitRulerCodec
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact authenticated original later code3 writer on the current
packed exceptional caller-word plane; preserve raw and outer payload.
No historical dispatcher alias. -/
def texLateDirectReturnCode : Fin 4 := 3

def texLaneGuidePackedLateDirectCode {b r : Nat} (hb : 0<b) (guidePos : 0<r) (x : Fin (r*UnitRulerB b)) :
    Fin (r*UnitRulerB b) :=
  let raw := stationarySlotOld guidePos x
  stationarySlotWord (stationarySlotPayload guidePos x)
    (unitRulerPack hb (unitRulerOld hb raw) texLateDirectReturnCode)

theorem texLaneGuidePackedLateDirectCodeFields {b r : Nat} (hb : 0<b) (guidePos : 0<r) (x : Fin (r*UnitRulerB b)) :
    let y := texLaneGuidePackedLateDirectCode hb guidePos x
    stationarySlotPayload guidePos y=stationarySlotPayload guidePos x ∧
    unitRulerBits (stationarySlotOld guidePos y)=texLateDirectReturnCode ∧
    unitRulerOld hb (stationarySlotOld guidePos y)=
      unitRulerOld hb (stationarySlotOld guidePos x) := by
  intro y
  unfold y texLaneGuidePackedLateDirectCode
  rw [stationarySlotPayload_word,stationarySlotOld_word]
  have fields := unitRulerPackFields hb
    (unitRulerOld hb (stationarySlotOld guidePos x)) texLateDirectReturnCode
  exact ⟨rfl,fields.2,fields.1⟩

def texOriginalLateDirectIngressAuthor {a b r : Nat} (hb : 0<b) (hr : 0<r) :
    Table 2 a (r*UnitRulerB b) :=
  fun q x y => if q=0 then
    ⟨1,x,texLaneGuidePackedLateDirectCode hb hr y,.stay,.right⟩
  else ⟨q,x,y,.stay,.stay⟩

/-- Later direct staged A remains at its true Aj. The first independent
B navigation guide is Bc−1 and its producing ingress row authors
the actual later-direct return instruction, then moves into Bc.
No child token is read by this route. -/
theorem texOriginalLateDirectFromStationaryActuallyAuthorsAndEntersBc {a b r : Nat}
    (hb : 0<b) (hr : 0<r) (guide : Fin (r*UnitRulerB b) → Bool)
    (c : Configuration 2 a (r*UnitRulerB b)) (entry : c.state=0)
    (D Bc : Int) (atB : c.headB=D) (span : D≤Bc-1)
    (chart : ∀ z,D≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ownsA ownsB permit : Int → Prop) (park : ownsA c.headA)
    (corridor : ∀ z,D≤z → z≤Bc-1 → ownsB z)
    (landing : ownsB Bc) (grant : permit (Bc-1)) :
    let near := texOriginalRetainedSeekParentRight (a:=a) guide
    let advance := texOriginalLateDirectIngressAuthor (a:=a) hb hr
    let T := phaseSpliceTable near advance (1 : Fin 2) (0 : Fin 2)
    let Q := run T (phaseSpliceOldCfg 2 c)
    let len := ((Bc-1)-D).toNat+1
    let w := Q (len+1)
    (∀ t<len+1,(Q t).state≠phaseSpliceNewMode 2 (1 : Fin 2)) ∧
    w=⟨phaseSpliceNewMode 2 (1 : Fin 2),c.tapeA,
      overwrite c.tapeB (Bc-1) (texLaneGuidePackedLateDirectCode hb hr (c.tapeB (Bc-1))),c.headA,Bc⟩ ∧
    (∀ t≤len+1,ownsA (Q t).headA ∧ ownsB (Q t).headB) ∧
    unitRulerBits (stationarySlotOld hr (w.tapeB (Bc-1)))=texLateDirectReturnCode ∧
    (∀ z,stationarySlotPayload hr (w.tapeB z)=stationarySlotPayload hr (c.tapeB z)) ∧
    (∀ z,unitRulerOld hb (stationarySlotOld hr (w.tapeB z))=
      unitRulerOld hb (stationarySlotOld hr (c.tapeB z))) ∧
    ∀ z,w.tapeB z≠c.tapeB z → permit z := by
  intro near advance T Q len w
  have order : c.headB≤Bc-1 := atB.symm ▸ span
  have actualChart : ∀ z,c.headB≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1) := by
    rw [atB]
    exact chart
  have actualCorridor : ∀ z,c.headB≤z → z≤Bc-1 → ownsB z := by
    rw [atB]
    exact corridor
  have paid : ReadOnlyBankRun near c len 1 c.headA (Bc-1) ownsA ownsB := by
    have h := texOriginalRetainedActualParentRight guide c entry (Bc-1) order actualChart ownsA ownsB
      park actualCorridor
    rw [atB] at h
    exact h
  let x : Configuration 2 a (r*UnitRulerB b) := ⟨0,c.tapeA,c.tapeB,c.headA,Bc-1⟩
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst near advance (1 : Fin 2) (0 : Fin 2) c len
    (congrArg Configuration.state paid.2.1) paid.1
  have init : phaseSpliceView (0 : Fin 2) (run near c len)=x :=
    congrArg (phaseSpliceView (0 : Fin 2)) paid.2.1
  have echo {a : Nat} (w : Int → Fin a) (z : Int) : overwrite w z (w z)=w := by
    funext l
    by_cases h : l=z <;> simp [overwrite,h]
  let word := texLaneGuidePackedLateDirectCode hb hr (c.tapeB (Bc-1))
  have actual : run advance x 1=⟨1,c.tapeA,overwrite c.tapeB (Bc-1) word,c.headA,Bc⟩ := by
    change step advance x=_
    unfold step
    change (⟨1,overwrite c.tapeA c.headA (c.tapeA c.headA),
      overwrite c.tapeB (Bc-1) word,c.headA+0,Bc-1+1⟩ : Configuration 2 a (r*UnitRulerB b))=_
    rw [echo,Int.add_zero,Int.sub_add_cancel]
  have final : w=⟨phaseSpliceNewMode 2 (1 : Fin 2),c.tapeA,
      overwrite c.tapeB (Bc-1) word,c.headA,Bc⟩ := by
    have h := post 0
    rw [init,actual] at h
    exact h
  have code := texLaneGuidePackedLateDirectCodeFields hb hr (c.tapeB (Bc-1))
  refine ⟨?_,final,?_,?_,?_,?_,?_⟩
  · intro t cap eq
    have less : t≤len := by omega
    have h : Q t=phaseSpliceOldCfg 2 (run near c t) := pre t less
    rw [h] at eq
    have val := congrArg Fin.val eq
    change (run near c t).state.val=2+1 at val
    have lim := (run near c t).state.isLt
    omega
  · intro t cap
    by_cases h : t≤len
    · have replay : Q t=phaseSpliceOldCfg 2 (run near c t) := pre t h
      rw [replay]
      exact paid.2.2 t h
    · have stop : t=len+1 := by omega
      rw [stop]
      change ownsA w.headA ∧ ownsB w.headB
      rw [final]
      exact ⟨park,landing⟩
  · rw [final]
    change unitRulerBits (stationarySlotOld hr (overwrite c.tapeB (Bc-1) word (Bc-1)))=_
    rw [overwrite,ite_eq_left rfl]
    exact code.2.1
  · intro z
    rw [final]
    change stationarySlotPayload hr (overwrite c.tapeB (Bc-1) word z)=_
    by_cases h : z=Bc-1
    · subst z
      rw [overwrite,ite_eq_left rfl]
      exact code.1
    · rw [overwrite,ite_eq_right h]
  · intro z
    rw [final]
    change unitRulerOld hb (stationarySlotOld hr (overwrite c.tapeB (Bc-1) word z))=_
    by_cases h : z=Bc-1
    · subst z
      rw [overwrite,ite_eq_left rfl]
      exact code.2.2
    · rw [overwrite,ite_eq_right h]
  · intro z changed
    rw [final] at changed
    change overwrite c.tapeB (Bc-1) word z≠c.tapeB z at changed
    by_cases h : z=Bc-1
    · subst z
      exact grant
    · exact False.elim (changed (ite_eq_right h))

end TwoTapes.Physical.Preparation
