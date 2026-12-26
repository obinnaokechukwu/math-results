module
public import WindowTexActualEitherTerminalSpliceMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualFirstIngressChoicePrefixMountedMaterial
public import WindowTexActualEpochMeasuredBankAppend

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact actual prefix of a two-terminal splice when neither
selected gate has occurred before the paid cut. This permits
the real negative comparator exit while both forward exits
are excluded, with no future hit assumed. -/
theorem texActualEitherTerminalSpliceBeforeCutMaterial {n m a b : Nat}
    (old : Table n a b) (next : Table m a b) (gate1 gate2 : Fin n) (launch : Fin m)
    (c : Configuration n a b) (paid : Nat)
    (earlier : ∀ t<paid,(run old c t).state≠gate1 ∧ (run old c t).state≠gate2) :
    let T:=texActualEitherTerminalSpliceMaterial old next gate1 gate2 launch
    let R:=run T (phaseSpliceOldCfg m c)
    ∀ t≤paid,R t=phaseSpliceOldCfg m (run old c t) := by
  intro T R
  have oldRow (q : Fin n) (x : Fin a) (y : Fin b) (other1 : q≠gate1) (other2 : q≠gate2) :
      let row:=old q x y
      T (phaseSpliceOldMode m q) x y=
        ⟨phaseSpliceOldMode m row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    have cap : (phaseSpliceOldMode m q).val<n := q.isLt
    have idx : (⟨(phaseSpliceOldMode m q).val,cap⟩ : Fin n)=q := Fin.ext rfl
    unfold T texActualEitherTerminalSpliceMaterial
    rw [dite_eq_left cap]
    dsimp only
    rw [idx,ite_eq_right (fun h=>h.elim other1 other2)]
  have retainedPrefix (t : Nat) (ht : t≤paid) : R t=phaseSpliceOldCfg m (run old c t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have before : t<paid := by omega
      change step T (R t)=phaseSpliceOldCfg m (step old (run old c t))
      rw [ih before.le]
      let x:=run old c t
      change step T (phaseSpliceOldCfg m x)=phaseSpliceOldCfg m (step old x)
      unfold step phaseSpliceOldCfg
      dsimp only
      rw [oldRow x.state _ _ (earlier t before).1 (earlier t before).2]
  exact retainedPrefix

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact genuine signed lane assembly. The real measured order
selects only its actually attained forward (8/10) or negative
(12) branch. The chosen suffix is measured from precisely that
reached configuration, and the unused branch is never assumed
to terminate. Both final physical modes, firstness, ownership
and actual run endpoint are returned on the one fixed table. -/
theorem texActualSignedLaneMeasuredBranchJoinMaterial {n a b : Nat}
    (order : Table 13 a b) (forward backward : Table n a b) (launch stop : Fin n)
    (c : Configuration 13 a b) (p d : Nat) (dp : 0<d)
    (ownsA ownsB : Int→Prop) (negative : Bool)
    (earlier : ∀ t<p,(run order c t).state≠8 ∧ (run order c t).state≠10 ∧ (run order c t).state≠12)
    (picked : if negative then (run order c p).state=12 else
      (run order c p).state=8∨(run order c p).state=10)
    (visits : ∀ t≤p,ownsA (run order c t).headA ∧ ownsB (run order c t).headB)
    (measured : TexEpochMeasuredBankCut (if negative then backward else forward)
      (phaseSpliceView launch (run order c p)) d stop ownsA ownsB) :
    let front:=texActualEitherTerminalSpliceMaterial order forward (8:Fin 13) 10 launch
    let full:=phaseSpliceTable front backward (⟨12,by omega⟩ : Fin (13+n)) launch
    let seed:=phaseSpliceOldCfg n (phaseSpliceOldCfg n c)
    let g0:=phaseSpliceOldMode n (phaseSpliceNewMode 13 stop)
    let g1:=phaseSpliceNewMode (13+n) stop
    let R:=run full seed
    let out:=run (if negative then backward else forward) (phaseSpliceView launch (run order c p)) d
    R (p+d)=(if negative then phaseSpliceNewCfg (13+n) out else phaseSpliceOldCfg n (phaseSpliceNewCfg 13 out)) ∧
    ((R (p+d)).state=g0∨(R (p+d)).state=g1) ∧
    (∀ t<p+d,(R t).state≠g0 ∧ (R t).state≠g1) ∧
    (∀ t≤p+d,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro front full seed g0 g1 R out
  let x:=run order c p
  let gate : Fin (13+n):=⟨12,by omega⟩
  let fseed:=phaseSpliceOldCfg n c
  let A:=run front fseed
  have noForward (t : Nat) (h : t<p) : (run order c t).state≠8∧(run order c t).state≠10 :=
    ⟨(earlier t h).1,(earlier t h).2.1⟩
  cases negative with
  | false=>
    change x.state=8∨x.state=10 at picked
    change TexEpochMeasuredBankCut forward (phaseSpliceView launch x) d stop ownsA ownsB at measured
    let tail:=run forward (phaseSpliceView launch x)
    have replay:=texActualEitherTerminalSpliceAtFirstMaterial order forward 8 10 launch c p picked noForward
    have first (t : Nat) (h : t≤p) : A t=phaseSpliceOldCfg n (run order c t) := replay.1 t h
    have next (i : Nat) : A (p+(i+1))=phaseSpliceNewCfg 13 (tail (i+1)) := replay.2 i
    have noNeg (t : Nat) (h : t<p+d) : (A t).state≠gate := by
      by_cases old : t≤p
      · rw [first t old]
        intro bad
        have e:=congrArg Fin.val bad
        change (run order c t).state.val=12 at e
        by_cases ht : t<p
        · exact (earlier t ht).2.2 (Fin.ext e)
        · have eq : t=p := by omega
          subst t
          rcases picked with hit|hit
          · have v:=congrArg Fin.val hit
            change (run order c p).state.val=8 at v
            omega
          · have v:=congrArg Fin.val hit
            change (run order c p).state.val=10 at v
            omega
      · have eq : t=p+(t-p-1+1) := by omega
        rw [eq,next]
        intro bad
        have e:=congrArg Fin.val bad
        change 13+(tail (t-p-1+1)).state.val=12 at e
        omega
    have keep (t : Nat) (h : t≤p+d) : R t=phaseSpliceOldCfg n (A t) :=
      texActualFirstIngressOldSpliceBeforeCutMaterial front backward gate launch fseed (p+d) noNeg t h
    have dEq : d-1+1=d := by omega
    have last : A (p+d)=phaseSpliceNewCfg 13 (tail d) := by rw [←dEq,next]
    have result : R (p+d)=phaseSpliceOldCfg n (phaseSpliceNewCfg 13 (tail d)) := by rw [keep _ le_rfl,last]
    refine ⟨result,?_,?_,?_⟩
    · rw [result]
      exact Or.inl (congrArg (fun i=>phaseSpliceOldMode n (phaseSpliceNewMode 13 i)) measured.hit)
    · intro t h
      rw [keep t h.le]
      have no1 : (phaseSpliceOldCfg n (A t)).state≠g1 := by
        intro bad
        have e:=congrArg Fin.val bad
        change (A t).state.val=13+n+stop.val at e
        have cap:=(A t).state.isLt
        omega
      refine ⟨?_,no1⟩
      by_cases old : t≤p
      · rw [first t old]
        intro bad
        have e:=congrArg Fin.val bad
        change (run order c t).state.val=13+stop.val at e
        have cap:=(run order c t).state.isLt
        omega
      · have localT : t-p-1+1<d := by omega
        have eq : t=p+(t-p-1+1) := by omega
        rw [eq,next]
        intro bad
        have e:=congrArg Fin.val bad
        change 13+(tail (t-p-1+1)).state.val=13+stop.val at e
        have stateVal : (tail (t-p-1+1)).state.val=stop.val := by omega
        exact measured.first _ localT (Fin.ext stateVal)
    · intro t h
      rw [keep t h]
      by_cases old : t≤p
      · rw [first t old]
        exact visits t old
      · have localT : t-p-1+1≤d := by omega
        have eq : t=p+(t-p-1+1) := by omega
        rw [eq,next]
        exact measured.visited _ localT
  | true=>
    change x.state=12 at picked
    change TexEpochMeasuredBankCut backward (phaseSpliceView launch x) d stop ownsA ownsB at measured
    let tail:=run backward (phaseSpliceView launch x)
    have before (t : Nat) (h : t≤p) : A t=phaseSpliceOldCfg n (run order c t) :=
      texActualEitherTerminalSpliceBeforeCutMaterial order forward (8:Fin 13) 10 launch c p noForward t h
    have hit : (A p).state=gate := by
      have pHit : (run order c p).state=12 := picked
      rw [before p le_rfl]
      change phaseSpliceOldMode n (run order c p).state=gate
      rw [pHit]
      rfl
    have early (t : Nat) (h : t<p) : (A t).state≠gate := by
      rw [before t h.le]
      intro bad
      have e:=congrArg Fin.val bad
      change (run order c t).state.val=12 at e
      exact (earlier t h).2.2 (Fin.ext e)
    have actual:=runPhaseSpliceAtFirst front backward gate launch fseed p hit early
    have same : phaseSpliceView launch (A p)=phaseSpliceView launch x := by rw [before p le_rfl]; rfl
    have old (t : Nat) (h : t≤p) : R t=phaseSpliceOldCfg n (phaseSpliceOldCfg n (run order c t)) :=
      (actual.1 t h).trans (congrArg (phaseSpliceOldCfg n) (before t h))
    have next (i : Nat) : R (p+(i+1))=phaseSpliceNewCfg (13+n) (tail (i+1)) := by
      have h:=actual.2 i
      change R (p+(i+1))=phaseSpliceNewCfg (13+n) (run backward (phaseSpliceView launch (A p)) (i+1)) at h
      rw [same] at h
      exact h
    have dEq : d-1+1=d := by omega
    have last : R (p+d)=phaseSpliceNewCfg (13+n) (tail d) := by rw [←dEq,next]
    refine ⟨last,?_,?_,?_⟩
    · rw [last]
      exact Or.inr (congrArg (phaseSpliceNewMode (13+n)) measured.hit)
    · intro t h
      by_cases prior : t≤p
      · rw [old t prior]
        have cap:=(run order c t).state.isLt
        constructor
        · intro bad
          have e:=congrArg Fin.val bad
          change (run order c t).state.val=13+stop.val at e
          omega
        · intro bad
          have e:=congrArg Fin.val bad
          change (run order c t).state.val=13+n+stop.val at e
          omega
      · have localT : t-p-1+1<d := by omega
        have eq : t=p+(t-p-1+1) := by omega
        rw [eq,next]
        constructor
        · intro bad
          have e:=congrArg Fin.val bad
          change 13+n+(tail (t-p-1+1)).state.val=13+stop.val at e
          have cap:=stop.isLt
          omega
        · intro bad
          have e:=congrArg Fin.val bad
          change 13+n+(tail (t-p-1+1)).state.val=13+n+stop.val at e
          have stateVal : (tail (t-p-1+1)).state.val=stop.val := by omega
          exact measured.first _ localT (Fin.ext stateVal)
    · intro t h
      by_cases prior : t≤p
      · rw [old t prior]
        exact visits t prior
      · have localT : t-p-1+1≤d := by omega
        have eq : t=p+(t-p-1+1) := by omega
        rw [eq,next]
        exact measured.visited _ localT

end TwoTapes.Physical.Preparation
