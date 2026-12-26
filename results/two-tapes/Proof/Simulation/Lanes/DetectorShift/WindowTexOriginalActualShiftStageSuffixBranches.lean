module
public import WindowTexOriginalActualPhaseSpliceUnhit
public import WindowTexActualSuccessShiftRetainBranchMaterial
public import WindowTexOriginalActualShiftAppendSaved
public import WindowTexOriginalActualSavedLeftSeekOnly
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One fixed nine-mode stage-suffix controller. Real retain
terminal 1 (empty append) takes the first saved-left seek; real
terminal 2 (nonempty append) takes the second seek and the actual
append writer. Both alternatives are installed once. The empty
branch never reads an incoming glyph, even when m=1. -/
def texOriginalActualShiftStageSuffixTable {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (wall : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool) :
    Table 9 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let retain := texActualSuccessShiftRetainBranchRows hp hd hh hr hg E lane wall
  let seek := texOriginalActualSavedLeftSeekRows (a:=TexActualSuccessShiftA p a) hg
  let empty := phaseSpliceTable retain seek (1:Fin 3) (0:Fin 2)
  let both := phaseSpliceTable empty seek (phaseSpliceOldMode 2 (2:Fin 3)) (0:Fin 2)
  let append := texOriginalShiftAppendSavedTable (a:=a) hp hd hh hr E lane hg false (texEpochSlotOneWindowCap (p:=p) (a:=a))
  phaseSpliceTable both append (phaseSpliceNewMode 5 (1:Fin 2)) (0:Fin 2)

/-- Actual alternate route selection in the same fixed table.
Literal local retained terminal selects the branch; no supplied
boolean controls whether saved append occurs. Measured component
outputs are linked by their exact physical configuration views.
This theorem transports the actual bank proofs, including actual
empty/no-empty firstness and every physical visit. -/
theorem texOriginalActualShiftStageSuffixBranches {a b : Nat}
    (retain : Table 3 a b) (seek append : Table 2 a b)
    (c : Configuration 3 a b) (_entry : c.state=0) (p q r : Nat) (_pp : 0<p) (qp : 0<q)
    (rStop : Configuration 3 a b)
    (retained : run retain c p=rStop)
    (early : ∀ t<p,(run retain c t).state=0)
    (branch : rStop.state=1∨rStop.state=2)
    (sStop : Configuration 2 a b)
    (sought : run seek (phaseSpliceView (0:Fin 2) rStop) q=sStop)
    (seekEarly : ∀ t<q,(run seek (phaseSpliceView (0:Fin 2) rStop) t).state≠1)
    (seekHit : sStop.state=1)
    (aStop : Configuration 2 a b)
    (appended : rStop.state=2 →0<r ∧ run append (phaseSpliceView (0:Fin 2) sStop) r=aStop ∧
      aStop.state=1 ∧ (∀ t<r,(run append (phaseSpliceView (0:Fin 2) sStop) t).state≠1))
    (ownsA ownsB : Int→Prop)
    (retainedVisits : ∀ t≤p,ownsA (run retain c t).headA ∧ ownsB (run retain c t).headB)
    (seekVisits : ∀ t≤q,ownsA (run seek (phaseSpliceView (0:Fin 2) rStop) t).headA ∧
      ownsB (run seek (phaseSpliceView (0:Fin 2) rStop) t).headB)
    (appendVisits : rStop.state=2 →∀ t≤r,ownsA (run append (phaseSpliceView (0:Fin 2) sStop) t).headA ∧
      ownsB (run append (phaseSpliceView (0:Fin 2) sStop) t).headB) :
    let empty := phaseSpliceTable retain seek (1:Fin 3) (0:Fin 2)
    let both := phaseSpliceTable empty seek (phaseSpliceOldMode 2 (2:Fin 3)) (0:Fin 2)
    let T := phaseSpliceTable both append (phaseSpliceNewMode 5 (1:Fin 2)) (0:Fin 2)
    let R := run T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    let paid := p+q+(if rStop.state=1 then 0 else r)
    let result := if rStop.state=1 then
      phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceNewCfg 3 sStop))
      else phaseSpliceNewCfg 7 aStop
    (∀ t<paid,(R t).state≠result.state) ∧ R paid=result ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t<paid,(R t).state≠(4:Fin 9) ∧ (R t).state≠(8:Fin 9)) := by
  intro empty both T R paid result
  let seed := phaseSpliceOldCfg 2 c
  let seekSeed := phaseSpliceView (0:Fin 2) rStop
  have noEmpty (t : Nat) (ht : t<p) : (run retain c t).state≠1 := by rw [early t ht]; decide
  have noMore (t : Nat) (ht : t<p) : (run retain c t).state≠2 := by rw [early t ht]; decide
  rcases branch with isEmpty|isMore
  · have hit : (run retain c p).state=1 := (congrArg Configuration.state retained).trans isEmpty
    obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst retain seek (1:Fin 3) (0:Fin 2) c p hit noEmpty
    have seekAfter (i : Nat) (hi : 0<i) : run empty seed (p+i)=phaseSpliceNewCfg 3 (run seek seekSeed i) := by
      have h := post (i-1)
      rw [show i-1+1=i by omega,retained] at h
      exact h
    have noOther (t : Nat) (ht : t<p+q) :
        (run empty seed t).state≠phaseSpliceOldMode 2 (2:Fin 3) := by
      by_cases before : t≤p
      · rw [pre t before]
        intro eq
        have v := congrArg Fin.val eq
        change (run retain c t).state.val=2 at v
        by_cases endT : t=p
        · rw [endT,retained,isEmpty] at v
          omega
        · rw [early t (by omega)] at v
          omega
      · have eq : t=p+(t-p) := by omega
        rw [eq,seekAfter _ (by omega)]
        intro bad
        have v := congrArg Fin.val bad
        change 3+(run seek seekSeed (t-p)).state.val=2 at v
        omega
    have sameBoth := texOriginalActualPhaseSpliceUnhit empty seek (phaseSpliceOldMode 2 (2:Fin 3)) (0:Fin 2)
      seed (p+q) noOther
    have noAppend (t : Nat) (ht : t<p+q) :
        (run both (phaseSpliceOldCfg 2 seed) t).state≠phaseSpliceNewMode 5 (1:Fin 2) := by
      rw [sameBoth t ht.le]
      intro eq
      have v := congrArg Fin.val eq
      change (run empty seed t).state.val=6 at v
      have lim := (run empty seed t).state.isLt
      omega
    have sameT := texOriginalActualPhaseSpliceUnhit both append (phaseSpliceNewMode 5 (1:Fin 2)) (0:Fin 2)
      (phaseSpliceOldCfg 2 seed) (p+q) noAppend
    have sameRun (t : Nat) (ht : t≤p+q) :
        R t=phaseSpliceOldCfg 2 (run both (phaseSpliceOldCfg 2 seed) t) := sameT t ht
    have clock : paid=p+q := by dsimp [paid]; rw [ite_eq_left isEmpty,Nat.add_zero]
    have out : result=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceNewCfg 3 sStop)) := ite_eq_left isEmpty
    have firstness : ∀ t<paid,(R t).state≠result.state := by
      intro t ht eq
      rw [clock] at ht
      rw [sameRun t ht.le,sameBoth t ht.le,out] at eq
      have v := congrArg Fin.val eq
      change (run empty seed t).state.val=3+sStop.state.val at v
      rw [seekHit] at v
      by_cases before : t≤p
      · rw [pre t before] at v
        have lim := (run retain c t).state.isLt
        change (run retain c t).state.val=3+1 at v
        omega
      · have time : t=p+(t-p) := by omega
        rw [time,seekAfter _ (by omega)] at v
        have typed : 3+(run seek seekSeed (t-p)).state.val=3+1 := v
        have h : (run seek seekSeed (t-p)).state=1 := Fin.ext (Nat.add_left_cancel typed)
        exact seekEarly _ (by omega) h
    refine ⟨firstness,?_,?_,?_⟩
    · rw [clock,sameRun _ le_rfl,sameBoth _ le_rfl,seekAfter q qp,sought,out]
    · intro t ht
      rw [clock] at ht
      rw [sameRun t ht,sameBoth t ht]
      by_cases before : t≤p
      · rw [pre t before]; exact retainedVisits t before
      · have time : t=p+(t-p) := by omega
        rw [time,seekAfter _ (by omega)]
        exact seekVisits _ (by omega)
    · intro t ht
      refine ⟨?_,?_⟩
      · intro eq
        have endState : result.state=(4:Fin 9) := by
          rw [out]
          change phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (phaseSpliceNewMode 3 sStop.state))=4
          exact congrArg (fun q : Fin 2=>phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (phaseSpliceNewMode 3 q))) seekHit
        exact firstness t ht (eq.trans endState.symm)
      · rw [clock] at ht
        rw [sameRun t ht.le,sameBoth t ht.le]
        intro eq
        have v := congrArg Fin.val eq
        change (run empty seed t).state.val=8 at v
        have lim := (run empty seed t).state.isLt
        omega
  · have other : rStop.state≠1 := by rw [isMore]; decide
    have sameEmpty := texOriginalActualPhaseSpliceUnhit retain seek (1:Fin 3) (0:Fin 2) c p noEmpty
    have hit : (run empty seed p).state=phaseSpliceOldMode 2 (2:Fin 3) := by
      rw [sameEmpty p le_rfl,retained]
      change phaseSpliceOldMode 2 rStop.state=phaseSpliceOldMode 2 (2:Fin 3)
      exact congrArg (phaseSpliceOldMode 2) isMore
    have earlyOther (t : Nat) (ht : t<p) : (run empty seed t).state≠phaseSpliceOldMode 2 (2:Fin 3) := by
      rw [sameEmpty t ht.le]
      intro eq
      have v := congrArg Fin.val eq
      change (run retain c t).state.val=2 at v
      rw [early t ht] at v
      omega
    obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst empty seek (phaseSpliceOldMode 2 (2:Fin 3)) (0:Fin 2) seed p hit earlyOther
    have seekAfter (i : Nat) (hi : 0<i) :
        run both (phaseSpliceOldCfg 2 seed) (p+i)=phaseSpliceNewCfg 5 (run seek seekSeed i) := by
      have h := post (i-1)
      rw [show i-1+1=i by omega,sameEmpty p le_rfl,retained] at h
      exact h
    have reached : run both (phaseSpliceOldCfg 2 seed) (p+q)=phaseSpliceNewCfg 5 sStop := by rw [seekAfter q qp,sought]
    have hitAppend : (run both (phaseSpliceOldCfg 2 seed) (p+q)).state=phaseSpliceNewMode 5 (1:Fin 2) :=
      (congrArg Configuration.state reached).trans (congrArg (phaseSpliceNewMode 5) seekHit)
    have noAppend (t : Nat) (ht : t<p+q) :
        (run both (phaseSpliceOldCfg 2 seed) t).state≠phaseSpliceNewMode 5 (1:Fin 2) := by
      by_cases before : t≤p
      · rw [pre t before,sameEmpty t before]
        intro eq
        have v := congrArg Fin.val eq
        change (run retain c t).state.val=6 at v
        have lim := (run retain c t).state.isLt
        omega
      · have time : t=p+(t-p) := by omega
        rw [time,seekAfter _ (by omega)]
        intro eq
        have v := congrArg Fin.val eq
        change 5+(run seek seekSeed (t-p)).state.val=6 at v
        have h : (run seek seekSeed (t-p)).state=1 := by apply Fin.ext; omega
        exact seekEarly _ (by omega) h
    obtain ⟨rp,appEnd,appHit,appEarly⟩ := appended isMore
    obtain ⟨preA,postA⟩ := runPhaseSpliceAtFirst both append (phaseSpliceNewMode 5 (1:Fin 2)) (0:Fin 2)
      (phaseSpliceOldCfg 2 seed) (p+q) hitAppend noAppend
    have preRun (t : Nat) (ht : t≤p+q) :
        R t=phaseSpliceOldCfg 2 (run both (phaseSpliceOldCfg 2 seed) t) := preA t ht
    have appAfter (i : Nat) (hi : 0<i) :
        R (p+q+i)=phaseSpliceNewCfg 7 (run append (phaseSpliceView (0:Fin 2) sStop) i) := by
      have h := postA (i-1)
      rw [show i-1+1=i by omega,reached] at h
      exact h
    have clock : paid=p+q+r := by dsimp [paid]; rw [ite_eq_right other]
    have out : result=phaseSpliceNewCfg 7 aStop := ite_eq_right other
    have firstness : ∀ t<paid,(R t).state≠result.state := by
      intro t ht eq
      rw [clock] at ht
      rw [out] at eq
      by_cases before : t≤p+q
      · rw [preRun t before] at eq
        have v := congrArg Fin.val eq
        change (run both (phaseSpliceOldCfg 2 seed) t).state.val=7+aStop.state.val at v
        have lim := (run both (phaseSpliceOldCfg 2 seed) t).state.isLt
        omega
      · have time : t=p+q+(t-(p+q)) := by omega
        rw [time,appAfter _ (by omega)] at eq
        have v := congrArg Fin.val eq
        change 7+(run append (phaseSpliceView (0:Fin 2) sStop) (t-(p+q))).state.val=7+aStop.state.val at v
        rw [appHit] at v
        have h : (run append (phaseSpliceView (0:Fin 2) sStop) (t-(p+q))).state=1 := by apply Fin.ext; omega
        exact appEarly _ (by omega) h
    refine ⟨firstness,?_,?_,?_⟩
    · rw [clock,appAfter r rp,appEnd,out]
    · intro t ht
      rw [clock] at ht
      by_cases before : t≤p+q
      · rw [preRun t before]
        by_cases initial : t≤p
        · rw [pre t initial,sameEmpty t initial]; exact retainedVisits t initial
        · have time : t=p+(t-p) := by omega
          rw [time,seekAfter _ (by omega)]
          exact seekVisits _ (by omega)
      · have time : t=p+q+(t-(p+q)) := by omega
        rw [time,appAfter _ (by omega)]
        exact appendVisits isMore _ (by omega)
    · intro t ht
      refine ⟨?_,?_⟩
      · rw [clock] at ht
        by_cases before : t≤p+q
        · rw [preRun t before]
          by_cases initial : t≤p
          · rw [pre t initial,sameEmpty t initial]
            intro eq
            have v := congrArg Fin.val eq
            change (run retain c t).state.val=4 at v
            have lim := (run retain c t).state.isLt
            omega
          · have time : t=p+(t-p) := by omega
            rw [time,seekAfter _ (by omega)]
            intro eq
            have v := congrArg Fin.val eq
            change 5+(run seek seekSeed (t-p)).state.val=4 at v
            omega
        · have time : t=p+q+(t-(p+q)) := by omega
          rw [time,appAfter _ (by omega)]
          intro eq
          have v := congrArg Fin.val eq
          change 7+(run append (phaseSpliceView (0:Fin 2) sStop) (t-(p+q))).state.val=4 at v
          omega
      · intro eq
        have endState : result.state=(8:Fin 9) := by
          rw [out]
          change phaseSpliceNewMode 7 aStop.state=8
          exact congrArg (phaseSpliceNewMode 7) appHit
        exact firstness t ht (eq.trans endState.symm)

end TwoTapes.Physical.Preparation
