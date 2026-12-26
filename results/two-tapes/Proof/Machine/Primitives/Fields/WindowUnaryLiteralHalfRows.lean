module
public import WindowUnaryHalfCore

public section
namespace TwoTapes.Physical.Preparation

@[expose] def literalHalfOdd (live : Nat → Bool) (i : Nat) : Bool :=
  decide (unaryLiveCount live i%2=1)

@[expose] def literalHalfSaw (live : Nat → Bool) (i : Nat) : Bool :=
  decide (0<unaryLiveCount (unaryHalfKept live) i)

theorem literalHalfOddNext (live : Nat → Bool) (i : Nat) :
    literalHalfOdd live (i+1)=
      (if live i then !(literalHalfOdd live i) else literalHalfOdd live i) := by
  let n := unaryLiveCount live i
  cases h : live i
  · have count : unaryLiveCount live (i+1)=n := by simp [n,unaryLiveCount,h]
    simp [literalHalfOdd,count,n]
  · have count : unaryLiveCount live (i+1)=n+1 := by simp [n,unaryLiveCount,h]
    have flipped : decide ((n+1)%2=1)= !(decide (n%2=1)) := by
      by_cases odd : n%2=1
      · have next : (n+1)%2≠1 := by omega
        simp [odd,next]
      · have next : (n+1)%2=1 := by omega
        simp [odd,next]
    simpa [literalHalfOdd,count,h,n] using flipped

theorem literalHalfSawNext (live : Nat → Bool) (i : Nat) :
    literalHalfSaw live (i+1)=(literalHalfSaw live i || (live i && literalHalfOdd live i)) := by
  let n := unaryLiveCount (unaryHalfKept live) i
  change decide (0<n+(if unaryHalfKept live i then 1 else 0))=
    (decide (0<n) || unaryHalfKept live i)
  cases h : unaryHalfKept live i
  · simp
  · simp

/-- The old four scan rows, unfolded directly from the authenticated
HalfCore; no reconstruction of an untracked historical Rows source. -/
theorem literalHalfScanRow {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (odd saw : Bool) (x : Fin a) (y : Fin b) (token : U.token (U.keepB y)=true) :
    let live := U.consumed y
    let keep := live && odd
    let nextOdd := if live then !odd else odd
    let nextSaw := saw || keep
    let write := U.putCount y keep
    unaryHalfTable U (unaryHalfScanMode odd saw) x y=
      if U.last (U.keepB y)=true then ⟨unaryHalfRewindMode nextSaw,x,write,.stay,.stay⟩
      else ⟨unaryHalfScanMode nextOdd nextSaw,x,write,.stay,.right⟩ := by
  cases odd <;> cases saw <;> simp [unaryHalfScanMode,unaryHalfTable,token]
  simp [show (3 : Fin 9).val=3 from rfl]

/-- The old two rewind rows of that same table. -/
theorem literalHalfRewindRow {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (saw : Bool) (x : Fin a) (y : Fin b) (token : U.token (U.keepB y)=true) :
    unaryHalfTable U (unaryHalfRewindMode saw) x y=
      if U.first (U.keepB y)=true then ⟨unaryHalfDoneMode saw,x,y,.stay,.stay⟩
      else ⟨unaryHalfRewindMode saw,x,y,.stay,.left⟩ := by
  cases saw
  · simp [unaryHalfTable,unaryHalfRewindMode,token,show (4 : Fin 9).val=4 from rfl]
  · simp [unaryHalfTable,unaryHalfRewindMode,token,show (5 : Fin 9).val=5 from rfl]

end TwoTapes.Physical.Preparation
