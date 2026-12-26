module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Measured physical cut with arbitrary actual writes. Unlike
ReadOnlyBankRun, no tape endpoint is prescribed; it is the
literal output of the real installed table run. -/
structure TexEpochMeasuredBankCut {n a b : Nat} (T : Table n a b) (c : Configuration n a b)
    (paid : Nat) (stop : Fin n) (ownsA ownsB : Int→Prop) : Prop where
  first : ∀ t<paid,(run T c t).state≠stop
  hit : (run T c paid).state=stop
  visited : ∀ t≤paid,ownsA (run T c t).headA ∧ ownsB (run T c t).headB

/-- Compose genuine measured physical banks with arbitrary writes.
The next seed is exactly the old reached configuration with only
its finite control viewed at the actual next launch. No physical
data or head is reset. All-prefix visits and first terminal mode
are derived from the same native splice semantics. -/
theorem texEpochMeasuredBankAppend {n m a b : Nat} (A : Table n a b) (B : Table m a b)
    (c : Configuration n a b) (p q : Nat) (gate : Fin n) (launch stop : Fin m)
    (ownsA ownsB : Int→Prop)
    (first : TexEpochMeasuredBankCut A c p gate ownsA ownsB)
    (second : TexEpochMeasuredBankCut B (phaseSpliceView launch (run A c p)) q stop ownsA ownsB)
    (qp : 0<q) :
    let T:=phaseSpliceTable A B gate launch
    let seed:=phaseSpliceOldCfg m c
    let out:=run T seed (p+q)
    TexEpochMeasuredBankCut T seed (p+q) (phaseSpliceNewMode n stop) ownsA ownsB ∧
    out=phaseSpliceNewCfg n (run B (phaseSpliceView launch (run A c p)) q) := by
  intro T seed out
  have join:=runPhaseSpliceAtFirst A B gate launch c p first.hit first.first
  have final : out=phaseSpliceNewCfg n (run B (phaseSpliceView launch (run A c p)) q) := by
    have h:=join.2 (q-1)
    rw [show q-1+1=q by omega] at h
    exact h
  refine ⟨⟨?_,?_,?_⟩,final⟩
  · intro t ht bad
    by_cases old : t≤p
    · change (run (phaseSpliceTable A B gate launch) (phaseSpliceOldCfg m c) t).state=_ at bad
      rw [join.1 t old] at bad
      have eq:=congrArg Fin.val bad
      have bound:=(run A c t).state.isLt
      change (run A c t).state.val=n+stop.val at eq
      omega
    · have localT : t-p-1+1<q := by omega
      have clock : t=p+(t-p-1+1) := by omega
      change (run (phaseSpliceTable A B gate launch) (phaseSpliceOldCfg m c) t).state=_ at bad
      rw [clock,join.2 _] at bad
      have eq:=congrArg Fin.val bad
      change n+(run B (phaseSpliceView launch (run A c p)) (t-p-1+1)).state.val=n+stop.val at eq
      exact second.first _ localT (Fin.ext (by omega))
  · change out.state=_
    rw [final]
    exact congrArg (phaseSpliceNewMode n) second.hit
  · intro t ht
    by_cases old : t≤p
    · change ownsA (run (phaseSpliceTable A B gate launch) (phaseSpliceOldCfg m c) t).headA ∧ _
      rw [join.1 t old]
      exact first.visited t old
    · have localT : t-p-1+1≤q := by omega
      have clock : t=p+(t-p-1+1) := by omega
      change ownsA (run (phaseSpliceTable A B gate launch) (phaseSpliceOldCfg m c) t).headA ∧ _
      rw [clock,join.2 _]
      exact second.visited _ localT

end TwoTapes.Physical.Preparation
