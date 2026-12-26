module
public import WindowTexOriginalActualFitStickySplice
public import WindowTexActualFixedLanePrefixMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualFitLanePaid (m used : Nat) : Nat :=
  ((m+2)+(m+m)+(2*m+1)+(6*m+1))+
  ((m+m+(m+m))+(m+m)+1+(m+m+(m+m))+1+(4*m+used+1)+(6*m+1))

def texOriginalActualFitStickyPrefixTable {k a b : Nat} (banks : Fin k→Table 90 a b) :
    (j : Nat)→j<k→Table (90*(j+1)) a b
  | 0,h=>banks ⟨0,h⟩
  | j+1,h=>texOriginalActualFitStickySplice
      (texOriginalActualFitStickyPrefixTable banks j (by omega)) (banks ⟨j+1,h⟩)
      (phaseSpliceNewMode (90*j) texOriginalActualFitFailed)
      (phaseSpliceNewMode (90*j) texOriginalActualFitPassed)
      (texOriginalActualFitStickyLaunch true) (texOriginalActualFitStickyLaunch false)

def texOriginalActualFitStickyStart {k a b : Nat} (banks : Fin k→Table 90 a b)
    (cost : Fin k→Nat) (base : Configuration 90 a b) : Nat→Configuration 90 a b
  | 0=>base
  | j+1=>if h:j<k then
      let old:=run (banks ⟨j,h⟩) (texOriginalActualFitStickyStart banks cost base j) (cost ⟨j,h⟩)
      phaseSpliceView (texOriginalActualFitStickyLaunch (decide (old.state=texOriginalActualFitFailed))) old
    else texOriginalActualFitStickyStart banks cost base j

/-- Literal fixed all-lane sticky fold. Each physical next
configuration is the actual previous reached output, with its
actual sticky terminal selecting next launch. No assumed
one-shot all-lane decision. -/
theorem texOriginalActualFitStickyPrefixMeasured {k a b : Nat}
    (banks : Fin k→Table 90 a b) (cost : Fin k→Nat) (positive : ∀ j,0<cost j)
    (base : Configuration 90 a b) (ownsA ownsB : Int→Prop)
    (measured : ∀ j : Fin k,
      let x:=texOriginalActualFitStickyStart banks cost base j.val
      let R:=run (banks j) x
      ((R (cost j)).state=texOriginalActualFitFailed∨(R (cost j)).state=texOriginalActualFitPassed) ∧
      (∀ t<cost j,(R t).state≠texOriginalActualFitFailed∧(R t).state≠texOriginalActualFitPassed) ∧
      (∀ t≤cost j,ownsA (R t).headA∧ownsB (R t).headB))
    (j : Nat) (hj : j<k) :
    let T:=texOriginalActualFitStickyPrefixTable banks j hj
    let seed:=texActualFixedLanePrefixSeedMaterial base j
    let paid:=texActualLaneClockMaterial cost (j+1)
    let R:=run T seed
    let final:=run (banks ⟨j,hj⟩) (texOriginalActualFitStickyStart banks cost base j) (cost ⟨j,hj⟩)
    R paid=phaseSpliceNewCfg (90*j) final ∧
    ((R paid).state=phaseSpliceNewMode (90*j) texOriginalActualFitFailed∨(R paid).state=phaseSpliceNewMode (90*j) texOriginalActualFitPassed) ∧
    (∀ t<paid,(R t).state≠phaseSpliceNewMode (90*j) texOriginalActualFitFailed∧
      (R t).state≠phaseSpliceNewMode (90*j) texOriginalActualFitPassed) ∧
    (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) := by
  induction j with
  | zero =>
    intro T seed paid R final
    have h:=measured ⟨0,hj⟩
    have bill : paid=cost ⟨0,hj⟩ := by
      unfold paid texActualLaneClockMaterial
      rw [dite_eq_left hj]
      exact Nat.zero_add _
    rw [bill]
    have zeroMode (q : Fin 90) : (phaseSpliceNewMode (90*0) q : Fin 90)=q := by
      apply Fin.ext
      change 90*0+q.val=q.val
      simp only [Nat.mul_zero,Nat.zero_add]
    have zeroCfg (x : Configuration 90 a b) : (phaseSpliceNewCfg (90*0) x : Configuration 90 a b)=x := by
      cases x
      unfold phaseSpliceNewCfg
      rw [zeroMode]
    have seedEq : seed=base := zeroCfg base
    have baseRun (t : Nat) : R t=run (banks ⟨0,hj⟩) base t := by
      change run (banks ⟨0,hj⟩) seed t=_
      rw [seedEq]
    refine ⟨?_,?_,?_,?_⟩
    · rw [baseRun]
      exact (zeroCfg _).symm
    · rw [baseRun]
      simp only [zeroMode]
      exact h.1
    · intro t ht
      rw [baseRun]
      simp only [zeroMode]
      exact h.2.1 t ht
    · intro t ht
      rw [baseRun]
      exact h.2.2 t ht
  | succ j ih =>
    intro T seed paid R final
    have hj0:j<k := by omega
    let old:=texOriginalActualFitStickyPrefixTable banks j hj0
    let oldSeed:=texActualFixedLanePrefixSeedMaterial base j
    let oldPaid:=texActualLaneClockMaterial cost (j+1)
    let oldOut:=run old oldSeed oldPaid
    let oldFinal:=run (banks ⟨j,hj0⟩) (texOriginalActualFitStickyStart banks cost base j) (cost ⟨j,hj0⟩)
    let fail:=phaseSpliceNewMode (90*j) texOriginalActualFitFailed
    let pass:=phaseSpliceNewMode (90*j) texOriginalActualFitPassed
    obtain ⟨oldPose,oldHit,oldEarly,oldVisits⟩:=ih hj0
    have pose : oldOut=phaseSpliceNewCfg (90*j) oldFinal := oldPose
    let next:=banks ⟨j+1,hj⟩
    let nextPaid:=cost ⟨j+1,hj⟩
    let nextSeed:=texOriginalActualFitStickyStart banks cost base (j+1)
    have test : oldOut.state=fail ↔ oldFinal.state=texOriginalActualFitFailed := by
      rw [pose]
      constructor
      · intro eq; apply Fin.ext
        have v:=congrArg Fin.val eq
        change 90*j+oldFinal.state.val=90*j+texOriginalActualFitFailed.val at v; omega
      · intro eq; exact congrArg (phaseSpliceNewMode (90*j)) eq
    have same : phaseSpliceView (if oldOut.state=fail then texOriginalActualFitStickyLaunch true else texOriginalActualFitStickyLaunch false) oldOut=nextSeed := by
      unfold nextSeed texOriginalActualFitStickyStart
      rw [dite_eq_left hj0]
      change _=phaseSpliceView (texOriginalActualFitStickyLaunch (decide (oldFinal.state=texOriginalActualFitFailed))) oldFinal
      by_cases eq:oldOut.state=fail
      · rw [ite_eq_left eq,pose]
        have last:=test.mp eq
        rw [decide_eq_true_eq.mpr last]
        rfl
      · rw [ite_eq_right eq,pose]
        have last:oldFinal.state≠texOriginalActualFitFailed := fun h=>eq (test.mpr h)
        rw [decide_eq_false_iff_not.mpr last]; rfl
    have nextMeasured:=measured ⟨j+1,hj⟩
    have join:=texOriginalActualFitStickySpliceAtFirst old next fail pass (texOriginalActualFitStickyLaunch true) (texOriginalActualFitStickyLaunch false)
      oldSeed oldPaid oldHit oldEarly
    have bill : paid=oldPaid+nextPaid := by unfold paid texActualLaneClockMaterial; rw [dite_eq_left hj]
    have preR (t : Nat) (ht : t≤oldPaid) : R t=phaseSpliceOldCfg 90 (run old oldSeed t) := join.1 t ht
    have postR (i : Nat) : R (oldPaid+(i+1))=phaseSpliceNewCfg (90*(j+1)) (run next nextSeed (i+1)) := by
      have h:=join.2 i
      rw [same] at h
      exact h
    have endPose : R paid=phaseSpliceNewCfg (90*(j+1)) final := by
      have h:=postR (nextPaid-1)
      rw [show nextPaid-1+1=nextPaid by have p:=positive ⟨j+1,hj⟩; omega] at h
      rw [bill]; exact h
    refine ⟨endPose,?_,?_,?_⟩
    · rw [endPose]
      rcases nextMeasured.1 with f|p
      · exact Or.inl (congrArg (phaseSpliceNewMode (90*(j+1))) f)
      · exact Or.inr (congrArg (phaseSpliceNewMode (90*(j+1))) p)
    · intro t ht
      by_cases before:t≤oldPaid
      · rw [preR t before]
        constructor
        · intro eq
          have v:=congrArg Fin.val eq
          change (run old oldSeed t).state.val=90*(j+1)+88 at v
          have bound:=(run old oldSeed t).state.isLt
          omega
        · intro eq
          have v:=congrArg Fin.val eq
          change (run old oldSeed t).state.val=90*(j+1)+89 at v
          have bound:=(run old oldSeed t).state.isLt
          omega
      · have il:t-oldPaid-1+1<nextPaid := by omega
        have time:t=oldPaid+(t-oldPaid-1+1) := by omega
        rw [time,postR (t-oldPaid-1)]
        obtain ⟨f,p⟩:=nextMeasured.2.1 _ il
        constructor
        · intro eq; apply f; apply Fin.ext
          have v:=congrArg Fin.val eq
          change 90*(j+1)+(run next nextSeed (t-oldPaid-1+1)).state.val=90*(j+1)+88 at v
          change (run next nextSeed (t-oldPaid-1+1)).state.val=88
          omega
        · intro eq; apply p; apply Fin.ext
          have v:=congrArg Fin.val eq
          change 90*(j+1)+(run next nextSeed (t-oldPaid-1+1)).state.val=90*(j+1)+89 at v
          change (run next nextSeed (t-oldPaid-1+1)).state.val=89
          omega
    · intro t ht
      by_cases before:t≤oldPaid
      · rw [preR t before]
        exact oldVisits t before
      · have il:t-oldPaid-1+1≤nextPaid := by omega
        have time:t=oldPaid+(t-oldPaid-1+1) := by omega
        rw [time,postR (t-oldPaid-1)]
        exact nextMeasured.2.2 _ il

end TwoTapes.Physical.Preparation
