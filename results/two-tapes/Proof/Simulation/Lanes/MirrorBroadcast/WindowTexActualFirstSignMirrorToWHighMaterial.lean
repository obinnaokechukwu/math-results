module
public import WindowTexOriginalActualRetainedReturnsToAuthoredEdge
public import WindowTexOriginalActualRetainedEdgeConsumes
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact original first sign route from attained mirror high:
one B-left crossing, reverse seek to the genuine W-left,
and forward seek to the independently authored W-high. -/
theorem texActualFirstSignMirrorToWHighMeasuredMaterial {a b k r : Nat}
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W : Int) (m : Nat) (fromMirror : W+Int.ofNat (6*m)<c.headB)
    (localChart : ∀ z,W≤z  →  z<c.headB  →  texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (wHigh : ∀ i≤6*m,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (ownsA ownsB : Int → Prop) (park : ownsA c.headA) (lease : ∀ z,W≤z  →  z≤c.headB  →  ownsB z) :
    let cross:=texOriginalActualRetainedLeaveLocalWLeft (a:=a)
    let leftSeek:=taggedSeekTable .b .reverse (fun _ : Fin a=>false) (texEpochRecordLeftRead hg)
    let stop:=fun w=>texEpochLaneGuideRead D hg w (Fin.last k)
    let seek:=texOriginalActualRetainedEdgeRewindTable (a:=a) stop true
    let T:=phaseSpliceTable (phaseSpliceTable cross leftSeek (1:Fin 2) (0:Fin 2)) seek
      (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)
    let paid:=1+((c.headB-1)-W).toNat+1+(6*m+1)
    ReadOnlyBankRun T seed paid (phaseSpliceNewMode 4 (1:Fin 2)) c.headA (W+Int.ofNat (6*m)) ownsA ownsB := by
  intro cross leftSeek stop seek T seed paid
  have nonneg : (0:Int)≤Int.ofNat (6*m) := Int.ofNat_le.mpr (Nat.zero_le _)
  have leftRoom : W≤c.headB-1 := by omega
  let x : Configuration 2 a (TexEpochRecordGuideSize r*b):=⟨0,c.tapeA,c.tapeB,c.headA,c.headB-1⟩
  have echo {q : Nat} (f : Int → Fin q) (z : Int) : overwrite f z (f z)=f := by
    funext i
    by_cases eq : i=z
    · simp [overwrite,eq]
    · simp [overwrite,eq]
  have crossed : run cross c 1=⟨1,c.tapeA,c.tapeB,c.headA,c.headB-1⟩ := by
    change step cross c=_
    unfold step
    have row : cross c.state (c.tapeA c.headA) (c.tapeB c.headB)=⟨1,c.tapeA c.headA,c.tapeB c.headB,.stay,.left⟩ := by
      rw [entry]
      rfl
    rw [row]
    simp [echo,Motion.delta,Int.sub_eq_add_neg]
  have crossRun : ReadOnlyBankRun cross c 1 1 c.headA (c.headB-1) ownsA ownsB := by
    refine ⟨?_,crossed,?_⟩
    · intro t ht bad
      have eq : t=0 := by omega
      subst t
      exact (by decide : (0:Fin 2)≠1) (entry.symm.trans bad)
    · intro t ht
      rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
      · change ownsA c.headA ∧ ownsB c.headB
        exact ⟨park,lease _ (by omega) le_rfl⟩
      · rw [crossed]
        change ownsA c.headA ∧ ownsB (c.headB-1)
        exact ⟨park,lease _ leftRoom (by omega)⟩
  have leftRun : ReadOnlyBankRun leftSeek x (((c.headB-1)-W).toNat+1) 1 c.headA W ownsA ownsB :=
    texOriginalActualRetainedParkedBReverse (texEpochRecordLeftRead hg) x rfl W leftRoom
      (fun z hz hi=>localChart z hz (by change z≤c.headB-1 at hi; omega)) ownsA ownsB park
      (fun z hz hi=>lease z hz (by change z≤c.headB-1 at hi; omega))
  let d:=((c.headB-1)-W).toNat+1
  have firstTwo:=readOnlyBankAppend cross leftSeek c 1 d 1 0 1
    c.headA (c.headB-1) c.headA W ownsA ownsB crossRun leftRun (by dsimp [d]; omega)
  let mid : Configuration 2 a (TexEpochRecordGuideSize r*b):=⟨0,c.tapeA,c.tapeB,c.headA,W⟩
  have addr (i : Nat) : signedRulerAddress mid.headB .right i=W+Int.ofNat i := by
    change W+1*Int.ofNat i=_
    rw [Int.one_mul]
  have row (xa : Fin a) (yb : Fin (TexEpochRecordGuideSize r*b)) :
      seek 0 xa yb=⟨if stop yb then 1 else 0,xa,yb,.stay,if stop yb then .stay else .right⟩ := rfl
  have chart (i : Nat) (hi : i<6*m+1) : stop (mid.tapeB (signedRulerAddress mid.headB .right i))=decide (i+1=6*m+1) := by
    rw [addr]
    exact (wHigh i (by omega)).trans (decide_eq_decide.mpr (by omega))
  have own (i : Nat) (hi : i<6*m+1) : ownsB (signedRulerAddress mid.headB .right i) := by
    rw [addr]
    have nn : (0:Int)≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le _)
    have lim : Int.ofNat i≤Int.ofNat (6*m) := Int.ofNat_le.mpr (by omega)
    exact lease _ (by omega) (by omega)
  obtain ⟨early,hit,atB,held⟩:=texMeasuredParkedBSeek seek (0:Fin 2) 1 stop .right row mid (6*m+1) (by omega) rfl
    chart ownsA ownsB park own
  have endB : (run seek mid (6*m+1)).headB=W+Int.ofNat (6*m) := by
    rw [atB,addr]
    have eq : 6*m+1-1=6*m := by omega
    rw [eq]
  have lastRun : ReadOnlyBankRun seek mid (6*m+1) 1 c.headA (W+Int.ofNat (6*m)) ownsA ownsB := by
    refine ⟨?_,?_,?_⟩
    · intro t ht bad
      exact (by decide : (0:Fin 2)≠1) ((early t ht).symm.trans bad)
    · let y:=run seek mid (6*m+1)
      have fields:=held (6*m+1) le_rfl
      have eta : y=⟨y.state,y.tapeA,y.tapeB,y.headA,y.headB⟩ := by cases y; rfl
      change y=_
      rw [eta,hit,fields.1,fields.2.1,fields.2.2.1,endB]
    · intro t ht
      exact ⟨(held t ht).2.2.2.1,(held t ht).2.2.2.2⟩
  have combined:=readOnlyBankAppend (phaseSpliceTable cross leftSeek 1 0) seek (phaseSpliceOldCfg 2 c) (1+d) (6*m+1)
    (phaseSpliceNewMode 2 (1:Fin 2)) 0 1 c.headA W c.headA (W+Int.ofNat (6*m)) ownsA ownsB firstTwo lastRun (by omega)
  have bill : paid=1+d+(6*m+1) := by dsimp [paid,d]; omega
  rw [bill]
  exact combined

end TwoTapes.Physical.Preparation
