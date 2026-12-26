module

public import WindowUnaryHalfPaint
import WindowUnaryHalfBack

public section

namespace TwoTapes.Physical.Preparation

/-- At every tick strictly before the genuinely measured 2s finish,
the local half bank is still running in a scan or rewind mode 0–5.
This excludes both normal exits and refusal, not only the observed
final code. -/
theorem unaryHalfActiveBeforeFinish {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (s : Nat) (c : Configuration 9 a b) (positive : 0<s)
    (entry : c.state=0) (head : unaryCountHeader U c.tapeB c.headB s)
    (ownsA ownsB scratchB : Int → Prop)
    (anchor : ownsA c.headA)
    (read : ∀ i : Nat, i<s → ownsB (unaryCountAddress c.headB i))
    (write : ∀ i : Nat, i<s → scratchB (unaryCountAddress c.headB i)) :
    ∀ t : Nat, t<2*s → (run (unaryHalfTable U) c t).state.val<6 := by
  let T := unaryHalfTable U
  let r := run T c
  let B := c.headB
  let live := unaryHalfOldLive U c.tapeB c.headB
  let after := r s
  let saw := literalHalfSaw live s
  have scans := actualUnaryHalfPaint U s c positive entry head ownsA ownsB scratchB anchor read write
  obtain ⟨image,afterA,_⟩ := scans s (Nat.le_refl _)
  have cutMode : after.state=unaryHalfRewindMode saw := by
    have q := image.state
    rw [ite_eq_left (Eq.refl s)] at q
    exact q
  have cutB : after.headB=unaryCountAddress B (s-1) := by
    have p := image.headB
    rw [Nat.min_eq_right (Nat.sub_le _ _)] at p
    exact p
  have headHeld : unaryCountHeader U after.tapeB B s := by
    intro i hi
    rw [image.keptB]
    exact head i hi
  have rewind := actualUnaryHalfBack U s saw B after positive cutMode cutB headHeld ownsA ownsB afterA read
  have append (d : Configuration 9 a b) (i j : Nat) : run T d (i+j)=run T (run T d i) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step T (run T d (i+j))=step T (run T (run T d i) j)
      rw [ih]
  have splice (t : Nat) : r (s+t)=run T after t := append c s t
  have scanBound (parity kept : Bool) : (unaryHalfScanMode parity kept).val<6 := by
    cases parity <;> cases kept <;> decide
  have rewindBound (kept : Bool) : (unaryHalfRewindMode kept).val<6 := by
    cases kept <;> decide
  intro t ht
  change (r t).state.val<6
  by_cases early : t≤s
  · have phase := (scans t early).1.state
    change (r t).state=(if t=s then unaryHalfRewindMode (literalHalfSaw live t)
      else unaryHalfScanMode (literalHalfOdd live t) (literalHalfSaw live t)) at phase
    rw [phase]
    by_cases same : t=s
    · rw [ite_eq_left same]
      exact rewindBound _
    · rw [ite_eq_right same]
      exact scanBound _ _
  · let i := t-s
    have clock : t=s+i := by dsimp only [i]; omega
    have bound : i<s := by dsimp only [i]; omega
    have pose := (rewind i (Nat.le_of_lt bound)).1
    have phase : (run T after i).state=unaryHalfRewindMode saw := by
      have eq := congrArg (fun x : Configuration 9 a b => x.state) pose
      change (run T after i).state=(if i=s then unaryHalfDoneMode saw else unaryHalfRewindMode saw) at eq
      rw [ite_eq_right (Nat.ne_of_lt bound)] at eq
      exact eq
    rw [clock,splice,phase]
    exact rewindBound _

end TwoTapes.Physical.Preparation
