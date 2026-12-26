module
public import WindowTexOriginalActualSignBranchMount
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The returned token is read on a genuine paid read-only row at
the actual child header origin. This finite choice latches positive
versus zero across the entire staged body and return-to-parent
route; it never probes a body cell as a header token. -/
def texActualFirstReturnTokenChoiceTableMaterial {a b : Nat} (token : Fin b→Bool) : Table 3 a b :=
  fun q x y=>if q=0 then ⟨if token y then 2 else 1,x,y,.stay,.stay⟩ else ⟨q,x,y,.stay,.stay⟩

theorem texActualFirstReturnTokenChoiceMeasuredMaterial {a b : Nat} (token : Fin b→Bool)
    (c : Configuration 3 a b) (entry : c.state=0) :
    run (texActualFirstReturnTokenChoiceTableMaterial token) c 1=
      ⟨if token (c.tapeB c.headB) then 2 else 1,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
  have echo {d : Nat} (w : Int→Fin d) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z
    · subst i
      simp [overwrite]
    · simp [overwrite,eq]
  change step (texActualFirstReturnTokenChoiceTableMaterial token) c=_
  unfold step texActualFirstReturnTokenChoiceTableMaterial
  dsimp only
  rw [ite_eq_left entry,echo,echo]
  change (⟨_,c.tapeA,c.tapeB,c.headA+0,c.headB+0⟩ : Configuration 3 a b)=_
  rw [Int.add_zero,Int.add_zero]

def texActualFirstReturnTokenBranchesTableMaterial {n m a b : Nat}
    (token : Fin b→Bool) (zero : Table n a b) (positive : Table m a b)
    (zeroLaunch : Fin n) (positiveLaunch : Fin m) : Table ((3+n)+m) a b :=
  phaseSpliceTable
    (phaseSpliceTable (texActualFirstReturnTokenChoiceTableMaterial token) zero 1 zeroLaunch)
    positive (phaseSpliceOldMode n 2) positiveLaunch

/-- The two disjoint physical branches consume the actually paid
token without a second election. Each branch's own measured first
terminal is retained; the other terminal is never seen during the
actual chosen run. -/
theorem texActualFirstReturnTokenBranchesMeasuredMaterial {n m a b : Nat}
    (token : Fin b→Bool) (zero : Table n a b) (positive : Table m a b)
    (zl : Fin n) (pl : Fin m) (c : Configuration 3 a b) (entry : c.state=0)
    (paid : Nat) (pp : 0<paid)
    (zeroOut : Configuration n a b) (positiveOut : Configuration m a b)
    (ownsA ownsB : Int→Prop) (parkA : ownsA c.headA) (parkB : ownsB c.headB)
    (zeroRun : token (c.tapeB c.headB)=false →
      TexOriginalMeasuredWriteBank zero ⟨zl,c.tapeA,c.tapeB,c.headA,c.headB⟩ paid zeroOut ownsA ownsB)
    (positiveRun : token (c.tapeB c.headB)=true →
      TexOriginalMeasuredWriteBank positive ⟨pl,c.tapeA,c.tapeB,c.headA,c.headB⟩ paid positiveOut ownsA ownsB) :
    let T:=texActualFirstReturnTokenBranchesTableMaterial token zero positive zl pl
    let seed:=phaseSpliceOldCfg m (phaseSpliceOldCfg n c)
    let out:=if token (c.tapeB c.headB) then phaseSpliceNewCfg (3+n) positiveOut
      else phaseSpliceOldCfg m (phaseSpliceNewCfg 3 zeroOut)
    TexOriginalMeasuredWriteBank T seed (1+paid) out ownsA ownsB ∧
    (∀ t<1+paid,(run T seed t).state≠phaseSpliceOldMode m (phaseSpliceNewMode 3 zeroOut.state) ∧
      (run T seed t).state≠phaseSpliceNewMode (3+n) positiveOut.state) := by
  intro T seed out
  let choose:=texActualFirstReturnTokenChoiceTableMaterial (a:=a) token
  let sign:=token (c.tapeB c.headB)
  let picked : Configuration 3 a b:=⟨if sign then 2 else 1,c.tapeA,c.tapeB,c.headA,c.headB⟩
  have actual : run choose c 1=picked := texActualFirstReturnTokenChoiceMeasuredMaterial token c entry
  have prior (t : Nat) (ht : t<1) : (run choose c t).state≠1 ∧ (run choose c t).state≠2 := by
    have h : t=0 := by omega
    subst t
    change c.state≠1 ∧ c.state≠2
    rw [entry]
    decide
  have choiceVisits (t : Nat) (ht : t≤1) :
      ownsA (run choose c t).headA ∧ ownsB (run choose c t).headB := by
    have h : t=0 ∨ t=1 := by omega
    rcases h with rfl|rfl
    · exact ⟨parkA,parkB⟩
    · rw [actual]
      exact ⟨parkA,parkB⟩
  obtain ⟨after,before,visits⟩:=texOriginalActualSignBranchMount choose zero positive 1 2 (by decide)
    zl pl c 1 picked actual prior sign rfl paid pp ownsA ownsB choiceVisits
    (fun hz=> (zeroRun hz).visits) (fun hp=> (positiveRun hp).visits)
  have endpoints : run T seed (1+paid)=out := by
    have h : run T seed (1+paid)=if sign then phaseSpliceNewCfg (3+n) (run positive (phaseSpliceView pl picked) paid)
      else phaseSpliceOldCfg m (phaseSpliceNewCfg 3 (run zero (phaseSpliceView zl picked) paid)) := after paid le_rfl pp
    change run T seed (1+paid)=if sign then phaseSpliceNewCfg (3+n) positiveOut
      else phaseSpliceOldCfg m (phaseSpliceNewCfg 3 zeroOut)
    by_cases yes : sign=true
    · have bank:=positiveRun yes
      rw [h]
      simp only [ite_eq_left yes]
      exact congrArg (phaseSpliceNewCfg (3+n)) bank.atStop
    · have no : sign=false := Bool.eq_false_iff.mpr yes
      have bank:=zeroRun no
      rw [h]
      simp only [ite_eq_right yes]
      exact congrArg (fun x=>phaseSpliceOldCfg m (phaseSpliceNewCfg 3 x)) bank.atStop
  have avoids (t : Nat) (ht : t<1+paid) :
      (run T seed t).state≠phaseSpliceOldMode m (phaseSpliceNewMode 3 zeroOut.state) ∧
      (run T seed t).state≠phaseSpliceNewMode (3+n) positiveOut.state := by
    by_cases pre : t≤1
    · have h : run T seed t=phaseSpliceOldCfg m (phaseSpliceOldCfg n (run choose c t)) := before t pre
      rw [h]
      have lim := (run choose c t).state.isLt
      constructor
      · intro eq
        have v:=congrArg Fin.val eq
        change (run choose c t).state.val=3+zeroOut.state.val at v
        omega
      · intro eq
        have v:=congrArg Fin.val eq
        change (run choose c t).state.val=3+n+positiveOut.state.val at v
        omega
    · let i:=t-1
      have clock : 1+i=t := by dsimp [i]; omega
      have ip : 0<i := by dsimp [i]; omega
      have il : i<paid := by dsimp [i]; omega
      have rebase : run T seed (1+i)=if sign then phaseSpliceNewCfg (3+n) (run positive (phaseSpliceView pl picked) i)
        else phaseSpliceOldCfg m (phaseSpliceNewCfg 3 (run zero (phaseSpliceView zl picked) i)) := after i il.le ip
      rw [←clock,rebase]
      by_cases yes : sign=true
      · rw [ite_eq_left yes]
        let runPos:=run positive (phaseSpliceView pl picked) i
        constructor
        · intro eq
          have v:=congrArg Fin.val eq
          change 3+n+runPos.state.val=3+zeroOut.state.val at v
          have lim:=zeroOut.state.isLt
          omega
        · intro eq
          have v:=congrArg Fin.val eq
          change 3+n+runPos.state.val=3+n+positiveOut.state.val at v
          exact (positiveRun yes).first i il (Fin.ext (Nat.add_left_cancel v))
      · have no : sign=false := Bool.eq_false_iff.mpr yes
        rw [ite_eq_right yes]
        let runZero:=run zero (phaseSpliceView zl picked) i
        constructor
        · intro eq
          have v:=congrArg Fin.val eq
          change 3+runZero.state.val=3+zeroOut.state.val at v
          exact (zeroRun no).first i il (Fin.ext (Nat.add_left_cancel v))
        · intro eq
          have v:=congrArg Fin.val eq
          change 3+runZero.state.val=3+n+positiveOut.state.val at v
          have lim:=runZero.state.isLt
          omega
  refine ⟨⟨?_,endpoints,visits⟩,avoids⟩
  intro t ht
  have h:=avoids t ht
  change (run T seed t).state≠out.state
  have mode : out=(if sign then phaseSpliceNewCfg (3+n) positiveOut else phaseSpliceOldCfg m (phaseSpliceNewCfg 3 zeroOut)) := rfl
  rw [mode]
  by_cases yes : sign=true
  · rw [ite_eq_left yes]
    exact h.2
  · rw [ite_eq_right yes]
    exact h.1

end TwoTapes.Physical.Preparation
