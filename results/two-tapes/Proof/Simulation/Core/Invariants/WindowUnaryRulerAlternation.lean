module

public import WindowUnaryRulerDoubleCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Physical A/B conjugacy: swap which head performs the real source
and destination work. This does not copy any tape or take a tick. -/
def rulerSwapCfg {s a b : Nat} (c : Configuration s a b) : Configuration s b a :=
  ⟨c.state,c.tapeB,c.tapeA,c.headB,c.headA⟩

def rulerSwapTable {s a b : Nat} (T : Table s a b) : Table s b a :=
  fun q y x =>
    let i := T q x y
    ⟨i.state,i.writeB,i.writeA,i.moveB,i.moveA⟩

theorem rulerSwapStep {s a b : Nat} (T : Table s a b) (c : Configuration s a b) :
    step (rulerSwapTable T) (rulerSwapCfg c)=rulerSwapCfg (step T c) := by
  rfl

theorem rulerSwapRun {s a b : Nat} (T : Table s a b) (c : Configuration s a b) (t : Nat) :
    run (rulerSwapTable T) (rulerSwapCfg c) t=rulerSwapCfg (run T c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (rulerSwapTable T) (run (rulerSwapTable T) (rulerSwapCfg c) t)=
      rulerSwapCfg (step T (run T c t))
    rw [ih]
    exact rulerSwapStep T _

/-- Summed physical doubling costs along the sizes 1,2,4,...,
exclusive of the unary counter work. No number of double passes
is asserted to have occurred on a physical input. -/
def rulerPowersClock : Nat → Nat
  | 0 => 0
  | s+1 => rulerPowersClock s+rulerDoubleCost (2^s)

theorem rulerPowersClockFormula (s : Nat) : rulerPowersClock s=5*(2^s-1)+s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change rulerPowersClock s+rulerDoubleCost (2^s)=5*(2^(s+1)-1)+(s+1)
    rw [ih,Nat.pow_succ]
    unfold rulerDoubleCost
    have large := Nat.two_pow_pos s
    omega

theorem rulerLongShortClockBound (s u : Nat) (_within : u≤s) :
    rulerPowersClock s+rulerPowersClock (s-u)≤12*(2^s) := by
  have exponentBound (n : Nat) : n≤2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      have pos := Nat.two_pow_pos n
      omega
  have mon (m n : Nat) (le : m≤n) : 2^m≤2^n := by
    have sum : m+(n-m)=n := by omega
    rw [← sum,Nat.pow_add]
    have pos : 0<2^(n-m) := Nat.two_pow_pos _
    have tiny : 1≤2^(n-m) := by omega
    have mul := Nat.mul_le_mul_left (2^m) tiny
    simpa only [Nat.mul_one] using mul
  have short : s-u≤s := Nat.sub_le _ _
  have small := mon (s-u) s short
  have es := exponentBound s
  have eu := exponentBound (s-u)
  rw [rulerPowersClockFormula,rulerPowersClockFormula]
  omega

end TwoTapes.Physical.Preparation
