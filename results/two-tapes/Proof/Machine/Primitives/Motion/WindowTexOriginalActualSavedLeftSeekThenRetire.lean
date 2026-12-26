module
public import WindowTexOriginalActualSavedLeftPaid
public import WindowTexOriginalActualSavedLeftSeekOnly
public import WindowTexCyclicMeasuredParkedBSeek
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Retained staging has physically reached W high and A is at
the true next append cell (or the far cap for an empty append).
The actual saved-left marker is on its named short corridor;
seek it with A parked, then erase it in one paid row before
any later recordLeft search. Even empty append retires the
marker. No logical data or validity bit is modified. -/
theorem texOriginalActualSavedLeftSeekThenRetire {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W : Int) (m : Nat) (_mp : 0<m) (atWall : c.headB=W+Int.ofNat (6*m))
    (chart : ∀ i≤m+1,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=m+1))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤m+1,ownsB (c.headB+Int.ofNat i))
    (grant : writesB (W+Int.ofNat (7*m+1))) :
    let seek := texOriginalActualSavedLeftSeekRows (a:=a) hg
    let erase := texOriginalActualSavedLeftRows (a:=a) hg false
    let T := phaseSpliceTable seek erase (1:Fin 2) (0:Fin 2)
    let n := m+2
    let R := run T (phaseSpliceOldCfg 2 c)
    let y := R (n+1)
    let S := W+Int.ofNat (7*m+1)
    (∀ t<n+1,(R t).state≠phaseSpliceNewMode 2 (1:Fin 2)) ∧ y.state=phaseSpliceNewMode 2 (1:Fin 2) ∧
    y.headA=c.headA ∧ y.headB=S ∧ y.tapeA=c.tapeA ∧
    texEpochRecordLeftRead hg (y.tapeB S)=false ∧
    (∀ z,z≠S→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ t≤n+1,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro seek erase T n R y S
  have row (x : Fin a) (w : Fin (TexEpochRecordGuideSize r*b)) :
      seek 0 x w=⟨if texEpochRecordLeftRead hg w then 1 else 0,x,w,.stay,
        if texEpochRecordLeftRead hg w then .stay else .right⟩ := rfl
  have seen (i : Nat) (hi : i<n) :
      texEpochRecordLeftRead hg (c.tapeB (signedRulerAddress c.headB .right i))=decide (i+1=n) := by
    simp only [signedRulerAddress,Motion.delta,Int.one_mul]
    exact (chart i (by dsimp [n] at hi; omega)).trans (decide_eq_decide.mpr (by dsimp [n]; omega))
  obtain ⟨early,hit,bHead,echo⟩ := texMeasuredParkedBSeek seek (0:Fin 2) (1:Fin 2) (texEpochRecordLeftRead hg) .right row c n
    (Nat.succ_pos _) entry seen ownsA ownsB park (fun i hi=>by simpa [signedRulerAddress,Motion.delta] using lease i (by dsimp [n] at hi; omega))
  have atS : (run seek c n).headB=S := by
    rw [bHead,atWall]
    simp only [signedRulerAddress,Motion.delta,Int.one_mul,show n-1=m+1 from rfl]
    dsimp [S]
    omega
  let x := phaseSpliceView (0:Fin 2) (run seek c n)
  have xA : x.headA=c.headA := (echo n le_rfl).1
  have xB : x.headB=S := atS
  have xTapeA : x.tapeA=c.tapeA := (echo n le_rfl).2.1
  have xTapeB : x.tapeB=c.tapeB := (echo n le_rfl).2.2.1
  obtain ⟨mode,aa,bb,ta,cleared,outside,other,raw,visits,_⟩ :=
    texOriginalActualSavedLeftPaid D hg false x rfl W m xB ownsA ownsB writesB
      (echo n le_rfl).2.2.2.1 (echo n le_rfl).2.2.2.2 (by rw [xB]; exact grant)
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst seek erase (1:Fin 2) (0:Fin 2) c n hit
    (fun t ht=>by rw [early t ht]; decide)
  have beforeRun (t : Nat) (ht : t≤n) : R t=phaseSpliceOldCfg 2 (run seek c t) := pre t ht
  have endExact : y=phaseSpliceNewCfg 2 (run erase x 1) := post 0
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht eq
    rw [beforeRun t (by omega)] at eq
    have v := congrArg Fin.val eq
    change (run seek c t).state.val=3 at v
    have bound := (run seek c t).state.isLt
    omega
  · rw [endExact]; exact congrArg (phaseSpliceNewMode 2) mode
  · rw [endExact]; exact aa.trans xA
  · rw [endExact]; exact bb.trans xB
  · rw [endExact]; exact ta.trans xTapeA
  · rw [endExact]; exact cleared
  · intro z hz; rw [endExact]; exact (outside z hz).trans (congrArg (fun tape=>tape z) xTapeB)
  · intro z j; rw [endExact]; exact (other z j).trans (by rw [xTapeB])
  · intro z; rw [endExact]; exact (raw z).trans (by rw [xTapeB])
  · intro t ht
    by_cases before : t≤n
    · rw [beforeRun t before]; exact ⟨(echo t before).2.2.2.1,(echo t before).2.2.2.2⟩
    · have eq : t=n+1 := by omega
      rw [eq,show R (n+1)=y from rfl,endExact]
      exact visits 1 le_rfl

end TwoTapes.Physical.Preparation
