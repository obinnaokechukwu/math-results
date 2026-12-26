module
public import WindowTexOriginalFixedGuidePlaneOldRun
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Fixed existing guide digit, with an independently selectable
record-left bit. The caller chooses its real finite field once. -/
def texOriginalDirectDepositLeftPlane {a b g : Nat} (positive : 0<g)
    (body : Table 2 a b) (sourceLow : Fin a → Bool)
    (set : Fin g → Bool → Fin g) : Table 2 a (g*b) :=
  fun state x y =>
    let row := body state x (stationarySlotOld positive y)
    let prior := stationarySlotPayload positive y
    let mark := if state=0 then set prior (sourceLow x) else prior
    ⟨row.state,row.writeA,stationarySlotWord mark row.writeB,row.moveA,row.moveB⟩

theorem texOriginalDirectDepositLeftPlaneStep {a b g : Nat} (positive : 0<g)
    (body : Table 2 a b) (sourceLow : Fin a → Bool) (set : Fin g → Bool → Fin g)
    (c : Configuration 2 a (g*b)) :
    texOriginalFixedGuidePlaneOldProject positive (step (texOriginalDirectDepositLeftPlane positive body sourceLow set) c)=
      step body (texOriginalFixedGuidePlaneOldProject positive c) := by
  let mark := if c.state=0 then set (stationarySlotPayload positive (c.tapeB c.headB))
    (sourceLow (c.tapeA c.headA)) else stationarySlotPayload positive (c.tapeB c.headB)
  let raw := texOriginalFixedGuidePlaneOldProject positive c
  let r := body c.state (c.tapeA c.headA) (raw.tapeB c.headB)
  have transport : (fun z=>stationarySlotOld positive
      (overwrite c.tapeB c.headB (stationarySlotWord mark r.writeB) z))=
      overwrite raw.tapeB c.headB r.writeB := by
    funext z
    change stationarySlotOld positive (overwrite c.tapeB c.headB (stationarySlotWord mark r.writeB) z)=
      overwrite (fun z=>stationarySlotOld positive (c.tapeB z)) c.headB r.writeB z
    by_cases h : z=c.headB
    · subst z
      simp only [overwrite,ite_true,stationarySlotOld_word]
    · simp only [overwrite,ite_eq_right h]
  exact congrArg (fun t : Int → Fin b=>
    (⟨r.state,overwrite c.tapeA c.headA r.writeA,t,c.headA+r.moveA.delta,c.headB+r.moveB.delta⟩ :
      Configuration 2 a b)) transport

theorem texOriginalDirectDepositLeftPlaneRun {a b g : Nat} (positive : 0<g)
    (body : Table 2 a b) (sourceLow : Fin a → Bool) (set : Fin g → Bool → Fin g)
    (c : Configuration 2 a (g*b)) (t : Nat) :
    texOriginalFixedGuidePlaneOldProject positive (run (texOriginalDirectDepositLeftPlane positive body sourceLow set) c t)=
      run body (texOriginalFixedGuidePlaneOldProject positive c) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change texOriginalFixedGuidePlaneOldProject positive
      (step (texOriginalDirectDepositLeftPlane positive body sourceLow set)
        (run (texOriginalDirectDepositLeftPlane positive body sourceLow set) c t))=_
    exact (texOriginalDirectDepositLeftPlaneStep positive body sourceLow set _).trans (congrArg (step body) ih)

/-- A real guided A-to-B deposit can author C's record-left marker
without a further physical scan. Every deposited address was the
actually scanned B address at its own tick, and A's low is true on
the real first scanned A only. Other guide fields and the underlying
old B behavior are unaffected. -/
theorem texOriginalDirectDepositActuallyAuthorsRecordLeft {a b g : Nat} (positive : 0<g)
    (body : Table 2 a b) (sourceLow : Fin a → Bool) (set : Fin g → Bool → Fin g)
    (mark : Fin g → Bool) (read : ∀ w f,mark (set w f)=f)
    (other : Fin g → Fin g) (preserves : ∀ w f,other (set w f)=other w)
    (c : Configuration 2 a (g*b)) (S C : Int) (n : Nat)
    (source : ∀ i<n,sourceLow (c.tapeA (S+Int.ofNat i))=decide (i=0))
    (positions : ∀ t<n,let x := run body (texOriginalFixedGuidePlaneOldProject positive c) t
      x.state=0 ∧ x.headA=S+Int.ofNat t ∧ x.headB=C+Int.ofNat t ∧ x.tapeA=c.tapeA) :
    let T := texOriginalDirectDepositLeftPlane positive body sourceLow set
    let R := run T c
    (∀ i<n,mark (stationarySlotPayload positive ((R n).tapeB (C+Int.ofNat i)))=decide (i=0)) ∧
    (∀ t≤n,∀ z,other (stationarySlotPayload positive ((R t).tapeB z))=
      other (stationarySlotPayload positive (c.tapeB z))) ∧
    (∀ z,(∀ i<n,z≠C+Int.ofNat i)→
      stationarySlotPayload positive ((R n).tapeB z)=stationarySlotPayload positive (c.tapeB z)) := by
  intro T R
  have frames (t : Nat) (cap : t≤n) :
      (∀ i<t,mark (stationarySlotPayload positive ((R t).tapeB (C+Int.ofNat i)))=decide (i=0)) ∧
      (∀ z,other (stationarySlotPayload positive ((R t).tapeB z))=
        other (stationarySlotPayload positive (c.tapeB z))) ∧
      (∀ z,(∀ i<t,z≠C+Int.ofNat i)→
        stationarySlotPayload positive ((R t).tapeB z)=stationarySlotPayload positive (c.tapeB z)) := by
    induction t with
    | zero =>
      refine ⟨?_,fun _=>rfl,fun _ _=>rfl⟩
      intro i h
      exact False.elim (Nat.not_lt_zero _ h)
    | succ t ih =>
      have small : t<n := by omega
      obtain ⟨marked,protect,outer⟩ := ih (Nat.le_of_lt cap)
      let x := R t
      have projected := texOriginalDirectDepositLeftPlaneRun positive body sourceLow set c t
      obtain ⟨st,ha,hb,hold⟩ := positions t small
      have mode : x.state=0 := (congrArg Configuration.state projected).trans st
      have a : x.headA=S+Int.ofNat t := (congrArg Configuration.headA projected).trans ha
      have b : x.headB=C+Int.ofNat t := (congrArg Configuration.headB projected).trans hb
      have tape : x.tapeA=c.tapeA := (congrArg Configuration.tapeA projected).trans hold
      have start : sourceLow (x.tapeA x.headA)=decide (t=0) := by rw [a,tape]; exact source t small
      let row := body x.state (x.tapeA x.headA) (stationarySlotOld positive (x.tapeB x.headB))
      let w := stationarySlotWord (set (stationarySlotPayload positive (x.tapeB x.headB)) (decide (t=0))) row.writeB
      have write : (R (t+1)).tapeB=overwrite x.tapeB x.headB w := by
        change (step T x).tapeB=_
        unfold step T texOriginalDirectDepositLeftPlane
        dsimp only
        rw [ite_eq_left mode,start]
      have readHere : stationarySlotPayload positive w=
          set (stationarySlotPayload positive (x.tapeB x.headB)) (decide (t=0)) :=
        stationarySlotPayload_word positive _ _
      refine ⟨?_,?_,?_⟩
      · intro i bound
        rw [write]
        by_cases same : i=t
        · subst i
          rw [←b,overwrite,ite_eq_left rfl,readHere]
          exact read _ _
        · have off : C+Int.ofNat i≠x.headB := by
            rw [b]
            intro eq
            exact same (Int.ofNat_inj.mp (Int.add_left_cancel eq))
          rw [overwrite,ite_eq_right off]
          exact marked i (by omega)
      · intro z
        rw [write]
        by_cases here : z=x.headB
        · subst z
          rw [overwrite,ite_eq_left rfl,readHere,preserves]
          exact protect _
        · rw [overwrite,ite_eq_right here]
          exact protect z
      · intro z no
        have off : z≠x.headB := by rw [b]; exact no t (Nat.lt_succ_self _)
        rw [write,overwrite,ite_eq_right off]
        exact outer z (fun i hi=>no i (by omega))
  exact ⟨(frames n (Nat.le_refl _)).1,fun t h=>(frames t h).2.1,(frames n (Nat.le_refl _)).2.2⟩

end TwoTapes.Physical.Preparation
