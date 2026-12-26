module
public import WindowTexActualSelectedArithmeticReverseMeasuredMaterial
public import WindowTexActualSelectedArithmeticOrdinarySeekMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- A true paid local arithmetic run on its literal eight-state bank.
The exact reverse writes are physical words, and each paid prefix
has either a whole-word echo or that same addressed actual write.
This witnesses immutable observers through every actual prefix, not
just endpoint preservation. -/
structure TexSelectedArithmeticMeasuredRun {a b : Nat}
    (R : Nat→Configuration 8 a b) (c : Configuration 8 a b)
    (putWord : Fin b→Bool→Bool→Fin b) (u paid : Nat)
    (ownsA ownsB : Int→Prop) : Prop where
  first : ∀ t<paid,(R t).state≠7
  stop : (R paid).state=7
  atA : (R paid).headA=c.headA
  atB : (R paid).headB=texSelectedArithReverseAddress c.headB (u-1)
  tapeA : ∀ t≤paid,(R t).tapeA=c.tapeA
  written : ∀ i<u,let z:=texSelectedArithReverseAddress c.headB i
    (R paid).tapeB z=putWord (c.tapeB z) (decide (i+1=u)) (decide (i=0))
  exterior : ∀ t≤paid,∀ z,(∀ i<u,z≠texSelectedArithReverseAddress c.headB i)→
    (R t).tapeB z=c.tapeB z
  physical : ∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB
  rowCustody : ∀ t≤paid,∀ z,
    (R t).tapeB z=c.tapeB z ∨ ∃ i<u,z=texSelectedArithReverseAddress c.headB i ∧
      (R t).tapeB z=putWord (c.tapeB z) (decide (i+1=u)) (decide (i=0))

private theorem texSelectedArithJoinRun {q a b : Nat} (T : Table q a b)
    (c : Configuration q a b) (j t : Nat) :
    run T c (j+t)=run T (run T c j) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (step T) ih

private theorem texSelectedArithReverseIndex (A : Int) (u i : Nat) (hi : i<u) :
    texSelectedArithReverseAddress (A+Int.ofNat (u-1)) i=A+Int.ofNat (u-1-i) := by
  unfold texSelectedArithReverseAddress
  simp only [Int.ofNat_eq_natCast]
  omega

/-- Actual ordinary branch: u paid seek rows from the genuine short
low (first seek row also reads the short-high discriminator), then
u paid reverse author rows on that exact reached mode3. No
classifier overhead in this branch. -/
theorem texActualSelectedArithmeticOrdinaryMeasured {a b : Nat}
    (shortHi longHi widthLo widthHi : Fin a→Bool)
    (putWord : Fin b→Bool→Bool→Fin b)
    (c : Configuration 8 a b) (start : c.state=0)
    (ordinary : shortHi (c.tapeA c.headA)=false)
    (u : Nat) (positive : 0<u)
    (source : ∀ i<u,
      widthLo (c.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧
      widthHi (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=u))
    (ownsA ownsB arithB : Int→Prop)
    (aGrant : ∀ i<u,ownsA (c.headA+Int.ofNat i))
    (bGrant : ∀ i<u,ownsB (texSelectedArithReverseAddress c.headB i) ∧
      arithB (texSelectedArithReverseAddress c.headB i)) :
    let T:=texActualSelectedPhysicalArithmeticTable shortHi longHi widthLo widthHi putWord
    TexSelectedArithmeticMeasuredRun (run T c) c putWord u (u+u) ownsA ownsB := by
  intro T
  let R:=run T c
  have highOwn : ownsB c.headB := by
    have h := (bGrant 0 positive).1
    change ownsB (c.headB-0) at h
    simpa using h
  obtain ⟨seekVisits,_,seekDone⟩ := texActualSelectedArithmeticOrdinarySeek
    shortHi longHi widthLo widthHi putWord c start ordinary u positive
    (fun i hi=>(source i hi).2) ownsA ownsB aGrant highOwn
  let mid:=R u
  obtain ⟨_,aPos,bPos,aHeld,bHeld,_,_⟩ := seekVisits u (Nat.le_refl _)
  have aMid : mid.headA=c.headA+Int.ofNat (u-1) := by
    change mid.headA=c.headA+Int.ofNat (min u (u-1)) at aPos
    rw [Nat.min_eq_right (Nat.sub_le _ _)] at aPos
    exact aPos
  have bMid : mid.headB=c.headB := bPos
  have tapeA : mid.tapeA=c.tapeA := aHeld
  have tapeB : mid.tapeB=c.tapeB := bHeld
  have reverseSource : ∀ i<u,
      widthLo (mid.tapeA (texSelectedArithReverseAddress mid.headA i))=decide (i+1=u) ∧
      widthHi (mid.tapeA (texSelectedArithReverseAddress mid.headA i))=decide (i=0) := by
    intro i hi
    rw [aMid,tapeA,texSelectedArithReverseIndex _ _ _ hi]
    have jlt : u-1-i<u := by omega
    have l : u-1-i=0 ↔ i+1=u := by omega
    have h : u-1-i+1=u ↔ i=0 := by omega
    simpa only [l,h] using source (u-1-i) jlt
  have reverseA : ∀ i<u,ownsA (texSelectedArithReverseAddress mid.headA i) := by
    intro i hi
    rw [aMid,texSelectedArithReverseIndex _ _ _ hi]
    exact aGrant _ (by omega)
  have reverseB : ∀ i<u,ownsB (texSelectedArithReverseAddress mid.headB i) ∧
      arithB (texSelectedArithReverseAddress mid.headB i) := by
    intro i hi
    rw [bMid]
    exact bGrant i hi
  obtain ⟨writeVisits,writeEarly,writeDone⟩ := texActualSelectedArithmeticReverseMeasured
    shortHi longHi widthLo widthHi putWord mid seekDone u positive reverseSource ownsA ownsB arithB reverseA reverseB
  let S:=run T mid
  have same (t : Nat) : R (u+t)=S t := texSelectedArithJoinRun T c u t
  have ending : R (u+u)=S u := same u
  have wr (t : Nat) (ht : t≤u) :=
    writeVisits t ht
  have endA : (S u).headA=c.headA := by
    have h := (wr u (Nat.le_refl _)).2.1
    change (S u).headA=texSelectedArithReverseAddress mid.headA (min u (u-1)) at h
    rw [Nat.min_eq_right (Nat.sub_le _ _),aMid,texSelectedArithReverseIndex _ _ _ (by omega)] at h
    have index : u-1-(u-1)=0 := Nat.sub_self _
    rw [index] at h
    simpa using h
  have endB : (S u).headB=texSelectedArithReverseAddress c.headB (u-1) := by
    have h := (wr u (Nat.le_refl _)).2.2.1
    change (S u).headB=texSelectedArithReverseAddress mid.headB (min u (u-1)) at h
    rw [Nat.min_eq_right (Nat.sub_le _ _),bMid] at h
    exact h
  have transport (t : Nat) (late : u<t) : R t=S (t-u) :=
    (congrArg R (show u+(t-u)=t by omega).symm).trans (same (t-u))
  change TexSelectedArithmeticMeasuredRun R c putWord u (u+u) ownsA ownsB
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht bad
    by_cases early : t≤u
    · have mode := (seekVisits t early).1
      change (R t).state=(if t=0 then 0 else if t=u then 3 else 2) at mode
      rw [bad] at mode
      by_cases z : t=0
      · rw [ite_eq_left z] at mode
        exact (by decide : (7:Fin 8)≠0) mode
      · rw [ite_eq_right z] at mode
        by_cases h : t=u
        · rw [ite_eq_left h] at mode
          exact (by decide : (7:Fin 8)≠3) mode
        · rw [ite_eq_right h] at mode
          exact (by decide : (7:Fin 8)≠2) mode
    · have sublt : t-u<u := by omega
      have eq := congrArg (fun x=>x.state) (transport t (by omega))
      have live : (S (t-u)).state=3 := writeEarly _ sublt
      exact (by decide : (7:Fin 8)≠3) (bad.symm.trans (eq.trans live))
  · exact (congrArg (fun x=>x.state) ending).trans writeDone
  · rw [ending]; exact endA
  · rw [ending]; exact endB
  · intro t ht
    by_cases early : t≤u
    · exact (seekVisits t early).2.2.2.1
    · rw [transport t (by omega)]
      exact ((wr (t-u) (by omega)).2.2.2.1).trans tapeA
  · intro i hi
    rw [ending]
    have got := (wr u (Nat.le_refl _)).2.2.2.2.1 i hi
    change (S u).tapeB (texSelectedArithReverseAddress mid.headB i)=
      putWord (mid.tapeB (texSelectedArithReverseAddress mid.headB i)) (decide (i+1=u)) (decide (i=0)) at got
    rw [bMid,tapeB] at got
    exact got
  · intro t ht z off
    by_cases early : t≤u
    · exact congrFun (seekVisits t early).2.2.2.2.1 z
    · rw [transport t (by omega)]
      have ext := (wr (t-u) (by omega)).2.2.2.2.2.1
      have raw := ext z (fun i hi=>by rw [bMid]; exact off i (by omega))
      exact raw.trans (congrFun tapeB z)
  · intro t ht
    by_cases early : t≤u
    · exact (seekVisits t early).2.2.2.2.2
    · rw [transport t (by omega)]
      have held := (wr (t-u) (by omega)).2.2.2.2.2.2
      exact ⟨held.1,held.2.1⟩
  · intro t ht z
    by_cases early : t≤u
    · exact Or.inl (congrFun (seekVisits t early).2.2.2.2.1 z)
    · rw [transport t (by omega)]
      by_cases inside : ∃ i<t-u,z=texSelectedArithReverseAddress mid.headB i
      · obtain ⟨i,hi,eq⟩ := inside
        have h := (wr (t-u) (by omega)).2.2.2.2.1 i hi
        change (S (t-u)).tapeB (texSelectedArithReverseAddress mid.headB i)=
          putWord (mid.tapeB (texSelectedArithReverseAddress mid.headB i)) (decide (i+1=u)) (decide (i=0)) at h
        rw [←eq,tapeB] at h
        right
        refine ⟨i,by omega,?_,h⟩
        rw [←bMid]; exact eq
      · left
        have h := (wr (t-u) (by omega)).2.2.2.2.2.1 z (fun i hi h=>inside ⟨i,hi,h⟩)
        exact h.trans (congrFun tapeB z)

end TwoTapes.Physical.Preparation
