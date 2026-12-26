module
public import WindowTexOriginalLateDirectReadbackCoupledRewind
public import WindowTexDirectSuffixActuallyReachesStationaryRecordLeft
public import WindowTexOriginalWritebackActualBothHomes
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The paid first reverse step leaves C, where the token ends. The
regional child shelf is then consumed backwards using its true first
bit, not a parent guide interpreted on unowned descendant scratch. -/
def texOriginalLateDirectChildHeaderBack {a b : Nat} (first : Fin b → Bool) : Table 3 a b :=
  fun q x y =>
    if q=0 then ⟨1,x,y,.stay,.left⟩
    else if q=1 then ⟨if first y then 2 else 1,x,y,.stay,.left⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalLateDirectChildHeaderBackMeasured {a b : Nat}
    (first : Fin b → Bool) (c : Configuration 3 a b)
    (Aj Bc : Int) (e : Nat) (pos : 0<e) (entry : c.state=0)
    (poseA : c.headA=Aj) (poseB : c.headB=Bc+Int.ofNat e)
    (chart : ∀ i<e,first (c.tapeB (Bc+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int → Prop) (park : ownsA Aj)
    (lease : ∀ i≤e,ownsB (Bc+Int.ofNat i)) (opcodeLease : ownsB (Bc-1)) :
    let T := texOriginalLateDirectChildHeaderBack first
    let R := run T c
    (∀ t≤e+1,(R t).state=(if t=0 then 0 else if t=e+1 then 2 else 1) ∧
      (R t).headA=Aj ∧ (R t).headB=Bc+Int.ofNat e-Int.ofNat t ∧
      (R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro T R t cap
  have echo {v : Nat} (f : Int → Fin v) (z : Int) : overwrite f z (f z)=f := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have bound (t : Nat) (h : t≤e+1) : ownsB (Bc+Int.ofNat e-Int.ofNat t) := by
    by_cases et : t≤e
    · have eq : Bc+Int.ofNat e-Int.ofNat t=Bc+Int.ofNat (e-t) := by
        have cast : Int.ofNat (e-t)=Int.ofNat e-Int.ofNat t := Int.ofNat_sub et
        rw [cast]
        omega
      rw [eq]
      exact lease _ (Nat.sub_le _ _)
    · have last : t=e+1 := by omega
      have eq : Bc+Int.ofNat e-Int.ofNat t=Bc-1 := by
        rw [last,show Int.ofNat (e+1)=Int.ofNat e+1 from Int.natCast_add_one e]
        omega
      exact eq.symm ▸ opcodeLease
  induction t with
  | zero =>
    refine ⟨?_,poseA,?_,rfl,rfl,poseA.symm ▸ park,?_⟩
    · change c.state=_
      simp [entry]
    · change c.headB=Bc+Int.ofNat e-0
      rw [Int.sub_zero]
      exact poseB
    · change ownsB c.headB
      rw [poseB]
      exact lease _ le_rfl
  | succ t ih =>
    have ht : t≤e := by omega
    obtain ⟨mode,ha,hb,ta,tb,_,_⟩ := ih (by omega)
    have next : R (t+1)=
        ⟨if t+1=e+1 then 2 else 1,c.tapeA,c.tapeB,Aj,Bc+Int.ofNat e-Int.ofNat (t+1)⟩ := by
      change step T (R t)=_
      unfold step
      dsimp only
      rw [mode,ha,hb,ta,tb]
      have motion : Bc+Int.ofNat e-Int.ofNat t+(-1)=Bc+Int.ofNat e-Int.ofNat (t+1) := by
        rw [show Int.ofNat (t+1)=Int.ofNat t+1 from Int.natCast_add_one t]
        omega
      let B:=Bc+Int.ofNat e-Int.ofNat t
      have row : T (if t=0 then 0 else if t=e+1 then 2 else 1) (c.tapeA Aj) (c.tapeB B)=
          ⟨if t+1=e+1 then 2 else 1,c.tapeA Aj,c.tapeB B,.stay,.left⟩ := by
        by_cases zero:t=0
        · have ne:t+1≠e+1 := by omega
          rw [ite_eq_left zero,ite_eq_right ne]
          rfl
        · have hne:t≠e+1 := by omega
          rw [ite_eq_right zero,ite_eq_right hne]
          have addr : B=Bc+Int.ofNat (e-t) := by
            change Bc+Int.ofNat e-Int.ofNat t=Bc+Int.ofNat (e-t)
            rw [show Int.ofNat (e-t)=Int.ofNat e-Int.ofNat t from Int.ofNat_sub ht]
            omega
          have letter : first (c.tapeB B)=decide (t+1=e+1) := by
            rw [addr]
            exact (chart (e-t) (by omega)).trans (decide_eq_decide.mpr (by omega))
          unfold T texOriginalLateDirectChildHeaderBack
          rw [ite_eq_right (by decide : (1:Fin 3)≠0),ite_eq_left rfl,letter]
          by_cases stop:t+1=e+1
          · rw [decide_eq_true stop,ite_eq_left (rfl : true=true),ite_eq_left stop]
          · rw [decide_eq_false stop,ite_eq_right (by decide : false≠true),ite_eq_right stop]
      change (⟨(T (if t=0 then 0 else if t=e+1 then 2 else 1) (c.tapeA Aj) (c.tapeB B)).state,
        overwrite c.tapeA Aj (T (if t=0 then 0 else if t=e+1 then 2 else 1) (c.tapeA Aj) (c.tapeB B)).writeA,
        overwrite c.tapeB B (T (if t=0 then 0 else if t=e+1 then 2 else 1) (c.tapeA Aj) (c.tapeB B)).writeB,
        Aj+(T (if t=0 then 0 else if t=e+1 then 2 else 1) (c.tapeA Aj) (c.tapeB B)).moveA.delta,
        B+(T (if t=0 then 0 else if t=e+1 then 2 else 1) (c.tapeA Aj) (c.tapeB B)).moveB.delta⟩ : Configuration 3 a b)=_
      rw [row,echo,echo]
      change (⟨if t+1=e+1 then 2 else 1,c.tapeA,c.tapeB,Aj+0,B+(-1)⟩ : Configuration 3 a b)=_
      have head : B+(-1)=Bc+Int.ofNat e-Int.ofNat (t+1) := motion
      rw [Int.add_zero,head]
    rw [next]
    refine ⟨?_,rfl,rfl,rfl,rfl,park,bound _ cap⟩
    change (if t+1=e+1 then (2:Fin 3) else 1)=(if t+1=0 then 0 else if t+1=e+1 then 2 else 1)
    rw [ite_eq_right (Nat.succ_ne_zero t)]

end TwoTapes.Physical.Preparation
