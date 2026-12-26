module
public import WindowTexActualFirstReturnCueLocalBankMeasuredMaterial
public import WindowTexActualFirstReturnMirroredShortCapMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exact newly selected 67-state token branch bank. Unlike
the old local67, its 24-state tail authors the actual entering
cues and exits the positive parent header to Dp. -/
def texActualFirstReturnCueLocalTableMaterial {a b p h k g : Nat}
    (hk : 0<k) (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (bp token first last : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Bool)
    (mark : Fin (TexOriginalSharedFrameB p b)→Fin k→Bool) (recordEnd : Fin (TexOriginalSharedFrameB p b)→Bool)
    (lowNav : Fin (2*TexSelectedAllocatorFullA p a)→Bool) :
    Table 67 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) :=
  let stage:=texActualFirstReturnStageAndRewindTableMaterial (a:=a) hp hd hh hr (texEpochRecordGuidePos hg) token last lowNav
  let tail:=texActualFirstReturnCueWriteHomesHeaderTableMaterial (a:=a) hk G hg hp hd hh hr E bp token last mark recordEnd lowNav
  let rev:=texActualFirstReturnPositiveHeaderReverseTableMaterial (a:=2*TexSelectedAllocatorFullA p a) first
  let tl:Fin 24:=0
  let z:=phaseSpliceTable stage tail (phaseSpliceNewMode 4 (1:Fin 2)) tl
  let pos:=phaseSpliceTable (phaseSpliceTable stage rev (phaseSpliceNewMode 4 (1:Fin 2)) (phaseSpliceOldMode 2 (0:Fin 2))) tail (phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2))) tl
  texActualFirstReturnTokenBranchesTableMaterial token z pos (0:Fin 30) (0:Fin 34)

/-- New selected range6 bank, literal mirrored K=1 cap followed
by the cue-bearing token branches. No cardinal casting or old
table identity. The cap stop is the genuine final homing state. -/
def texActualFirstReturnCue79TableMaterial {a b p h k g : Nat}
    (hk : 0<k) (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (put : Fin (2*TexSelectedAllocatorFullA p a)→Bool→Bool→Fin (2*TexSelectedAllocatorFullA p a))
    (loB hiB : Fin (TexOriginalSharedFrameB p b)→Bool)
    (lowCap lowNav : Fin (2*TexSelectedAllocatorFullA p a)→Bool)
    (bp token first last : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Bool)
    (mark : Fin (TexOriginalSharedFrameB p b)→Fin k→Bool) (recordEnd : Fin (TexOriginalSharedFrameB p b)→Bool) :
    Table 79 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) :=
  phaseSpliceTable (texActualFirstReturnMirroredShortCapTableMaterial G hg put loB hiB lowCap)
    (texActualFirstReturnCueLocalTableMaterial hk G hg hp hd hh hr E bp token first last mark recordEnd lowNav)
    (phaseSpliceNewMode (3+2) (phaseSpliceNewMode (2+2) (2:Fin 3))) 0

/-- The true positive lane count implies the existing range6 width
admits the actual new 79-mode table. No exceptional fake lane. -/
theorem texActualFirstReturnCue79FitsMaterial (k : Nat) (hk : 0<k) :
    79≤70+11*k := by omega

/-- Exact measured splice of the two real reached bank segments,
including both possible token-branch terminal exclusions. The
local continuation starts at the actual cap endpoint and state0;
it is not re-elected independently. -/
theorem texActualFirstReturnCue79MeasuredJoinMaterial {A B : Nat}
    (cap : Table 12 A B) (localBank : Table 67 A B)
    (c mid : Configuration 12 A B) (out : Configuration 67 A B)
    (p q : Nat) (qp : 0<q) (ownsA ownsB : Int→Prop)
    (midStop : mid.state=phaseSpliceNewMode (3+2) (phaseSpliceNewMode (2+2) (2:Fin 3)))
    (capRun : TexOriginalMeasuredWriteBank cap c p mid ownsA ownsB)
    (localRun : TexOriginalMeasuredWriteBank localBank (phaseSpliceView (0:Fin 67) mid) q out ownsA ownsB)
    (both : ∀ t<q,(run localBank (phaseSpliceView (0:Fin 67) mid) t).state≠(32:Fin 67) ∧
      (run localBank (phaseSpliceView (0:Fin 67) mid) t).state≠(66:Fin 67)) :
    let T:=phaseSpliceTable cap localBank (phaseSpliceNewMode (3+2) (phaseSpliceNewMode (2+2) (2:Fin 3))) (0:Fin 67)
    let R:=run T (phaseSpliceOldCfg 67 c)
    TexOriginalMeasuredWriteBank T (phaseSpliceOldCfg 67 c) (p+q) (phaseSpliceNewCfg 12 out) ownsA ownsB ∧
    (∀ t<p+q,(R t).state≠phaseSpliceNewMode 12 (32:Fin 67) ∧ (R t).state≠phaseSpliceNewMode 12 (66:Fin 67)) := by
  intro T R
  have joined:=texOriginalMeasuredWriteBankAppend cap localBank c mid 0 out p q qp ownsA ownsB capRun localRun
  rw [midStop] at joined
  refine ⟨joined,?_⟩
  have hit : (run cap c p).state=phaseSpliceNewMode (3+2) (phaseSpliceNewMode (2+2) (2:Fin 3)) :=
    (congrArg Configuration.state capRun.atStop).trans midStop
  have early : ∀ t<p,(run cap c t).state≠phaseSpliceNewMode (3+2) (phaseSpliceNewMode (2+2) (2:Fin 3)) := by
    intro t ht
    rw [←midStop]
    exact capRun.first t ht
  have transfer:=runPhaseSpliceAtFirst cap localBank (phaseSpliceNewMode (3+2) (phaseSpliceNewMode (2+2) (2:Fin 3))) 0 c p hit early
  intro t ht
  by_cases pre : t≤p
  · have h : R t=phaseSpliceOldCfg 67 (run cap c t) := transfer.1 t pre
    rw [h]
    constructor
    · intro bad
      have v:=congrArg Fin.val bad
      change (run cap c t).state.val=44 at v
      have bound:=(run cap c t).state.isLt
      omega
    · intro bad
      have v:=congrArg Fin.val bad
      change (run cap c t).state.val=78 at v
      have bound:=(run cap c t).state.isLt
      omega
  · let i:=t-p-1
    have exactClock : p+(i+1)=t := by dsimp [i]; omega
    have h:=transfer.2 i
    rw [capRun.atStop] at h
    have same : R t=phaseSpliceNewCfg 12 (run localBank (phaseSpliceView (0:Fin 67) mid) (i+1)) := by
      rw [←exactClock]
      exact h
    rw [same]
    have lim : i+1<q := by omega
    have avoided:=both (i+1) lim
    constructor
    · intro bad
      apply avoided.1
      apply Fin.ext
      have v:=congrArg Fin.val bad
      change 12+(run localBank (phaseSpliceView (0:Fin 67) mid) (i+1)).state.val=12+32 at v
      change (run localBank (phaseSpliceView (0:Fin 67) mid) (i+1)).state.val=32
      omega
    · intro bad
      apply avoided.2
      apply Fin.ext
      have v:=congrArg Fin.val bad
      change 12+(run localBank (phaseSpliceView (0:Fin 67) mid) (i+1)).state.val=12+66 at v
      change (run localBank (phaseSpliceView (0:Fin 67) mid) (i+1)).state.val=66
      omega

end TwoTapes.Physical.Preparation
