module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual measured read/write bank: the recorded endpoint is a
literal run equality, not an independently supplied chart. -/
structure TexOriginalMeasuredWriteBank {n a b : Nat} (T : Table n a b) (c : Configuration n a b)
    (paid : Nat) (out : Configuration n a b) (ownsA ownsB : Int→Prop) : Prop where
  first : ∀ t<paid,(run T c t).state≠out.state
  atStop : run T c paid=out
  visits : ∀ t≤paid,ownsA (run T c t).headA ∧ ownsB (run T c t).headB

theorem texOriginalMeasuredWriteBankAppend {n m a b : Nat}
    (old : Table n a b) (next : Table m a b) (c out : Configuration n a b)
    (launch : Fin m) (finish : Configuration m a b) (p q : Nat) (qp : 0<q)
    (ownsA ownsB : Int→Prop)
    (first : TexOriginalMeasuredWriteBank old c p out ownsA ownsB)
    (second : TexOriginalMeasuredWriteBank next (phaseSpliceView launch out) q finish ownsA ownsB) :
    TexOriginalMeasuredWriteBank (phaseSpliceTable old next out.state launch) (phaseSpliceOldCfg m c)
      (p+q) (phaseSpliceNewCfg n finish) ownsA ownsB := by
  let R := run (phaseSpliceTable old next out.state launch) (phaseSpliceOldCfg m c)
  have hit : (run old c p).state=out.state := congrArg Configuration.state first.atStop
  have early (t : Nat) (ht : t<p) : (run old c t).state≠out.state := first.first t ht
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst old next out.state launch c p hit early
  have after (i : Nat) (ip : 0<i) : R (p+i)=phaseSpliceNewCfg n (run next (phaseSpliceView launch out) i) := by
    have h := post (i-1)
    rw [show i-1+1=i by omega,first.atStop] at h
    exact h
  refine ⟨?_,(after q qp).trans (congrArg (phaseSpliceNewCfg n) second.atStop),?_⟩
  · intro t ht eq
    by_cases before : t≤p
    · rw [pre t before] at eq
      have v := congrArg Fin.val eq
      change (run old c t).state.val=n+finish.state.val at v
      have lim := (run old c t).state.isLt
      omega
    · have time : t=p+(t-p) := by omega
      change (R t).state=(phaseSpliceNewCfg n finish).state at eq
      rw [time,after (t-p) (by omega)] at eq
      have v := congrArg Fin.val eq
      change n+(run next (phaseSpliceView launch out) (t-p)).state.val=n+finish.state.val at v
      exact second.first _ (by omega) (Fin.ext (Nat.add_left_cancel v))
  · intro t ht
    by_cases before : t≤p
    · rw [pre t before]
      exact first.visits t before
    · have time : t=p+(t-p) := by omega
      change ownsA (R t).headA ∧ ownsB (R t).headB
      rw [time,after (t-p) (by omega)]
      exact second.visits _ (by omega)

end TwoTapes.Physical.Preparation
