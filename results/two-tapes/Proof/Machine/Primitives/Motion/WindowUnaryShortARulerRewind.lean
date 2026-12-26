module
public import WindowUnarySignedRulerDrive
public import WindowPhysicalReadOnlyBankAppend

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- At the real end of a short ruler copy, A is at its high cell;
rewinding it can be paid without moving B beyond the local high. -/
theorem shortARulerRewind {a b : Nat} (low : Fin a → Bool) (c : Configuration 2 a b)
    (Ap : Int) (m : Nat) (positive : 0<m) (entry : c.state=0)
    (atHigh : c.headA=Ap+Int.ofNat (m-1))
    (guide : ∀ i<m, low (c.tapeA (Ap+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int → Prop)
    (leaseA : ∀ i<m, ownsA (Ap+Int.ofNat i)) (parkedB : ownsB c.headB) :
    ReadOnlyBankRun (signedRulerDriveTable low .left .stay false) c m 1 Ap c.headB ownsA ownsB := by
  have address (i : Nat) (hi : i<m) :
      signedRulerAddress c.headA .left i=Ap+Int.ofNat (m-1-i) := by
    have cast : Int.ofNat (m-1-i)=Int.ofNat (m-1)-Int.ofNat i := Int.ofNat_sub (by omega)
    rw [atHigh,cast]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul]
    omega
  have bFixed (i : Nat) : signedRulerAddress c.headB .stay i=c.headB := by
    simp [signedRulerAddress,Motion.delta]
  obtain ⟨early,done,owned⟩ := signedRulerDriveRun low .left .stay false c m positive entry
    (fun i hi => by
      rw [address i hi]
      have row := guide (m-1-i) (by omega)
      have index : (m-1-i=0) ↔ i+1=m := by omega
      exact row.trans (decide_eq_decide.mpr index))
    ownsA ownsB (fun i hi => by rw [address i hi]; exact leaseA _ (by omega))
    (fun i _ => by rw [bFixed]; exact parkedB)
  refine ⟨?_,?_,owned⟩
  · intro t lt
    rw [early t lt]
    change (0 : Fin 2)≠1
    decide
  · have row : run (signedRulerDriveTable low .left .stay false) c m =
        ⟨1,c.tapeA,c.tapeB,signedRulerAddress c.headA .left (m-1),
          signedRulerAddress c.headB .stay (m-1)⟩ := done
    rw [row,address (m-1) (by omega),bFixed,Nat.sub_self]
    have zero : Ap+Int.ofNat 0=Ap := Int.add_zero _
    rw [zero]

end TwoTapes.Physical.Preparation
