module
public import WindowTexOriginalActualPhaseSpliceUnhit
public import WindowTexActualMovingSignReadFromWHighMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact same fixed finite table for both physical sign-read
branches. The real read terminal determines which local measured
rows execute. Negative branch is not a different P; the unchosen
range stays unhit and old physical rows are conserved. -/
theorem texOriginalActualSignBranchMount {q n p a b : Nat}
    (read : Table q a b) (nonnegative : Table n a b) (negative : Table p a b)
    (posId negId : Fin q) (different : posId≠negId)
    (posLaunch : Fin n) (negLaunch : Fin p)
    (c : Configuration q a b) (clock : Nat) (endRead : Configuration q a b)
    (actual : run read c clock=endRead)
    (early : ∀ t<clock,(run read c t).state≠posId ∧ (run read c t).state≠negId)
    (sign : Bool) (signRead : endRead.state=if sign then negId else posId)
    (paid : Nat) (_pp : 0<paid) (ownsA ownsB : Int→Prop)
    (readVisits : ∀ t≤clock,ownsA (run read c t).headA ∧ ownsB (run read c t).headB)
    (posVisits : sign=false→∀ t≤paid,
      ownsA (run nonnegative (phaseSpliceView posLaunch endRead) t).headA ∧
      ownsB (run nonnegative (phaseSpliceView posLaunch endRead) t).headB)
    (negVisits : sign=true→∀ t≤paid,
      ownsA (run negative (phaseSpliceView negLaunch endRead) t).headA ∧
      ownsB (run negative (phaseSpliceView negLaunch endRead) t).headB) :
    let first := phaseSpliceTable read nonnegative posId posLaunch
    let T := phaseSpliceTable first negative (phaseSpliceOldMode n negId) negLaunch
    let R := run T (phaseSpliceOldCfg p (phaseSpliceOldCfg n c))
    (∀ i≤paid,0<i→R (clock+i)=if sign then
      phaseSpliceNewCfg (q+n) (run negative (phaseSpliceView negLaunch endRead) i)
      else phaseSpliceOldCfg p (phaseSpliceNewCfg q (run nonnegative (phaseSpliceView posLaunch endRead) i))) ∧
    (∀ t≤clock,R t=phaseSpliceOldCfg p (phaseSpliceOldCfg n (run read c t))) ∧
    (∀ t≤clock+paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro first T R
  cases sign with
  | false =>
    have hit : (run read c clock).state=posId := (congrArg Configuration.state actual).trans signRead
    obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst read nonnegative posId posLaunch c clock hit (fun t ht=>(early t ht).1)
    have suffix (i : Nat) (ip : 0<i) : run first (phaseSpliceOldCfg n c) (clock+i)=
        phaseSpliceNewCfg q (run nonnegative (phaseSpliceView posLaunch endRead) i) := by
      have h := post (i-1)
      rw [show i-1+1=i by omega,actual] at h
      exact h
    have unhit (t : Nat) (ht : t<clock+paid) :
        (run first (phaseSpliceOldCfg n c) t).state≠phaseSpliceOldMode n negId := by
      by_cases before : t≤clock
      · rw [pre t before]
        intro eq
        have v := congrArg Fin.val eq
        have h : (run read c t).state=negId := Fin.ext v
        by_cases atClock : t=clock
        · rw [atClock,hit] at h
          exact different h
        · exact (early t (by omega)).2 h
      · have time : t=clock+(t-clock) := by omega
        rw [time,suffix _ (by omega)]
        intro eq
        have v := congrArg Fin.val eq
        change q+(run nonnegative (phaseSpliceView posLaunch endRead) (t-clock)).state.val=negId.val at v
        have lim := negId.isLt
        omega
    have lift := texOriginalActualPhaseSpliceUnhit first negative (phaseSpliceOldMode n negId) negLaunch
      (phaseSpliceOldCfg n c) (clock+paid) unhit
    have liftR (t : Nat) (ht : t≤clock+paid) :
        R t=phaseSpliceOldCfg p (run first (phaseSpliceOldCfg n c) t) := lift t ht
    refine ⟨?_,?_,?_⟩
    · intro i hi ip
      change R (clock+i)=phaseSpliceOldCfg p (phaseSpliceNewCfg q (run nonnegative (phaseSpliceView posLaunch endRead) i))
      rw [liftR _ (by omega),suffix i ip]
    · intro t ht
      rw [liftR t (by omega),pre t ht]
    · intro t ht
      rw [liftR t ht]
      by_cases before : t≤clock
      · rw [pre t before]; exact readVisits t before
      · have time : t=clock+(t-clock) := by omega
        rw [time,suffix _ (by omega)]
        exact posVisits rfl _ (by omega)
  | true =>
    have noPos : ∀ t<clock,(run read c t).state≠posId := fun t ht=>(early t ht).1
    have firstLift := texOriginalActualPhaseSpliceUnhit read nonnegative posId posLaunch c clock noPos
    have hit : (run first (phaseSpliceOldCfg n c) clock).state=phaseSpliceOldMode n negId := by
      rw [firstLift clock le_rfl,actual]
      exact congrArg (phaseSpliceOldMode n) signRead
    have earlyNeg (t : Nat) (ht : t<clock) :
        (run first (phaseSpliceOldCfg n c) t).state≠phaseSpliceOldMode n negId := by
      rw [firstLift t ht.le]
      intro eq
      have v := congrArg Fin.val eq
      change (run read c t).state.val=negId.val at v
      exact (early t ht).2 (Fin.ext v)
    obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst first negative (phaseSpliceOldMode n negId) negLaunch
      (phaseSpliceOldCfg n c) clock hit earlyNeg
    have preR (t : Nat) (ht : t≤clock) :
        R t=phaseSpliceOldCfg p (run first (phaseSpliceOldCfg n c) t) := pre t ht
    have suffix (i : Nat) (ip : 0<i) : R (clock+i)=phaseSpliceNewCfg (q+n)
        (run negative (phaseSpliceView negLaunch endRead) i) := by
      have h := post (i-1)
      rw [show i-1+1=i by omega,firstLift clock le_rfl,actual] at h
      exact h
    refine ⟨fun i _ ip=>suffix i ip,?_,?_⟩
    · intro t ht; rw [preR t ht,firstLift t ht]
    · intro t ht
      by_cases before : t≤clock
      · rw [preR t before,firstLift t before]; exact readVisits t before
      · have time : t=clock+(t-clock) := by omega
        rw [time,suffix _ (by omega)]
        exact negVisits rfl _ (by omega)

end TwoTapes.Physical.Preparation
