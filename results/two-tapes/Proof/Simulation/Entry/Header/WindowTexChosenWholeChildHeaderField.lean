module

public import WindowTexFirstChildHeaderAbiField

public section

namespace TwoTapes.Physical.Preparation

/-- The whole selected e-token child header, including the exact last
landing of a stop-at-last physical copy, lies in the chosen recursive
B arena. These are field authorities, not a claim of materialized
words. In particular the theorem need not read Bc+e. -/
theorem texChosenWholeChildHeaderField (Bp : Int) (s blocks : Nat)
    (positive : 0<s) (enough : 2≤blocks) (nonunit : 0<texShortExponent s) :
    let L := 2^s
    let e := texShortExponent s
    let m := 2^e
    let k := shortPlacementChildOffset s L m blocks
    let Bc := unaryCountAddress Bp k
    let read := epochBChosenRead Bp blocks L
    let write := texChosenChildHeaderWrite Bp s L m e blocks
    (∀ i<e, read (unaryCountAddress Bc i) ∧ write (unaryCountAddress Bc i)) ∧
    (∀ z, write z → Bc≤z ∧ z≤unaryCountAddress Bc (e-1) ∧
      ¬texChosenParentReturnWrite Bp s L m blocks z ∧
      ¬epochBChosenRulerWrite Bp s L m blocks z) := by
  intro L e m k Bc read write
  obtain ⟨_,_,rulerSeparate⟩ := texEpochChosenRootPlacementLease Bp s blocks positive enough
  obtain ⟨_,_,retSeparate⟩ := texChosenFirstChildHeaderField Bp s blocks positive enough nonunit
  have small (n : Nat) : n<2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      have p := Nat.two_pow_pos n
      omega
  have u : 0<texShortScale s := by unfold texShortScale; omega
  have eRoom : e+1≤s := by
    change texShortExponent s+1≤s
    unfold texShortExponent
    omega
  have recursive : 2*m≤L := by
    calc
      2*m=2^(e+1) := by change 2*2^e=2^(e+1); rw [Nat.pow_succ,Nat.mul_comm]
      _≤L := Nat.pow_le_pow_right (by decide : 0<2) eRoom
  have nested : k+epochBChosenSpan blocks m≤epochBChosenSpan blocks L :=
    epochBChosenNestedArenaFits s L m blocks (Nat.le_of_lt (small s)) (Nat.two_pow_pos _) recursive
  have span : m≤epochBChosenSpan blocks m := by
    unfold epochBChosenSpan
    have c : 1≤2*(blocks+6) := by omega
    have grow := Nat.mul_le_mul_right m c
    simpa only [Nat.one_mul] using grow
  have address (i : Nat) : unaryCountAddress Bc i=unaryCountAddress Bp (k+i) := by
    change Bp+(k : Int)+(i : Int)=Bp+((k+i : Nat) : Int)
    rw [Int.natCast_add,Int.add_assoc]
  refine ⟨?_,?_⟩
  · intro i hi
    rw [address]
    have mRoom : i<m := Nat.lt_trans hi (small e)
    exact ⟨⟨k+i,by omega,rfl⟩,⟨i,hi,rfl⟩⟩
  · intro z own
    obtain ⟨i,hi,atZ⟩ := own
    have atExact : z=unaryCountAddress Bc i := atZ.trans (address i).symm
    have begin : Bc≤z := by
      rw [atExact]
      change Bc≤Bc+Int.ofNat i
      have nonnegative : 0≤Int.ofNat i := Int.natCast_nonneg _
      omega
    have lastPos : z≤unaryCountAddress Bc (e-1) := by
      rw [atExact]
      change Bc+Int.ofNat i≤Bc+Int.ofNat (e-1)
      have lift : Int.ofNat i≤Int.ofNat (e-1) := Int.ofNat_le.mpr (by omega)
      omega
    refine ⟨begin,lastPos,retSeparate _ ⟨i,hi,atZ⟩,?_⟩
    intro ruler
    have before := rulerSeparate z ruler
    change z<Bc-1 at before
    omega

end TwoTapes.Physical.Preparation
