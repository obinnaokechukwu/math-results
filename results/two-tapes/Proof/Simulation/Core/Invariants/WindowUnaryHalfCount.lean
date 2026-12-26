module

public import WindowUnaryHalfCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

theorem unaryLiveCountCongr {a b : Nat → Bool} {n : Nat}
    (same : ∀ i : Nat, i<n → a i=b i) : unaryLiveCount a n=unaryLiveCount b n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    change unaryLiveCount a i+(if a i then 1 else 0)=unaryLiveCount b i+(if b i then 1 else 0)
    rw [ih (fun j hi => same j (by omega)),same i (by omega)]

theorem unaryLiveCountPureTrue (a : Nat → Bool) (n : Nat)
    (all : ∀ i : Nat, i<n → a i=true) : unaryLiveCount a n=n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    change unaryLiveCount a i+(if a i then 1 else 0)=i+1
    rw [ih (fun j hj => all j (by omega)),all i (by omega)]; rfl

/-- Pure count of the actual ordered sparse filter; paired live
tokens need not have consecutive positions on the physical tape. -/
theorem unaryHalfCount (live : Nat → Bool) (n : Nat) :
    unaryLiveCount (unaryHalfKept live) n=unaryLiveCount live n/2 := by
  induction n with
  | zero => simp [unaryLiveCount]
  | succ i ih =>
    change unaryLiveCount (unaryHalfKept live) i+(if unaryHalfKept live i then 1 else 0)=
      (unaryLiveCount live i+(if live i then 1 else 0))/2
    rw [ih]
    unfold unaryHalfKept
    by_cases h : live i=true
    · rw [h]
      by_cases odd : unaryLiveCount live i%2=1
      · simp only [odd,decide_true,Bool.true_and,ite_true]
        omega
      · have even : unaryLiveCount live i%2=0 := by omega
        simp only [odd,decide_false,Bool.true_and,ite_true,ite_eq_right (show ¬((false:Bool)=true) from by decide)]
        omega
    · have dead : live i=false := by
        cases q : live i
        · rfl
        · exact (h q).elim
      rw [dead]
      simp

theorem unaryHalfSuccessful (live : Nat → Bool) (n : Nat) :
    (0<unaryLiveCount (unaryHalfKept live) n) ↔ (2≤unaryLiveCount live n) := by
  rw [unaryHalfCount]
  omega

/-- All-s Schedule's actual consumed image is an all-live unary
input for the first arithmetic pass. No second startup input tape. -/
theorem unaryHalfAllLiveAfterCount {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (cells : Int → Fin b) (B : Int) (s : Nat)
    (ready : unaryCountProgress U cells B s s) :
    unaryLiveCount (unaryHalfOldLive U cells B) s=s := by
  apply unaryLiveCountPureTrue
  intro i inside
  change U.consumed (cells (unaryCountAddress B i))=true
  exact (ready i inside).trans (by simp [inside])

end TwoTapes.Physical.Preparation
