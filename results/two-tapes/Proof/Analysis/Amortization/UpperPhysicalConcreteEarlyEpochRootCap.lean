module
public import UpperPhysicalClockTreeExponentInvoice
import Lean.Elab.Tactic.Omega
@[expose] public section
namespace TwoTapes.Schedule

/-- A uniform finite bound for the genuinely small early exponents.
This deliberately crude monotone scalar is needed only below the
fixed cutoff in the normalized asymptotic ledger. -/
def texConcreteEarlyEpochRootCap (C:Nat):Nat→Nat
  | 0=>C
  | e+1=>2^(e+1)*texConcreteEarlyEpochRootCap C e+
      C*(2^(e+1)+2^(e+1)*2^(e+1))

theorem texConcreteEarlyEpochRootCapMonotone (C:Nat):
    ∀ i j,i≤j→texConcreteEarlyEpochRootCap C i≤texConcreteEarlyEpochRootCap C j:=by
  intro i j
  induction j with
  | zero=>
    intro h
    have e:i=0:=by omega
    subst i
    exact Nat.le_refl _
  | succ j ih=>
    intro h
    by_cases e:i=j+1
    · rw [e]
    · have il:i≤j:=by omega
      have p:1≤(2:Nat)^(j+1):=Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0<2))
      have a:=Nat.mul_le_mul_right (texConcreteEarlyEpochRootCap C j) p
      have b:texConcreteEarlyEpochRootCap C j≤2^(j+1)*texConcreteEarlyEpochRootCap C j:=by
        simpa only [Nat.one_mul] using a
      exact (ih il).trans (b.trans (Nat.le_add_right _ _))

theorem clockSum_const_bound (f:Nat→Nat)(n cap:Nat)(point:∀ j<n,f j≤cap):
    clockSum f n≤n*cap:=by
  induction n with
  | zero=>simp [clockSum]
  | succ n ih=>
    rw [clockSum,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun j h=>point j (by omega))) (point n (by omega))

/-- Every actual exponent-indexed recursive invoice pays at most this
fixed finite scalar. This reads the same physical tree's local debit
and recursive children, without any independent early-cost premise. -/
theorem ClockTree.TexExponentInvoice.earlyRootCap {C e:Nat}{tree:ClockTree}
    (invoice:ClockTree.TexExponentInvoice C e tree):
    tree.elapsed≤texConcreteEarlyEpochRootCap C e:=by
  induction invoice with
  | unit u v localClock=>exact localClock
  | positive e u v failed kids pos localClock recur ih=>
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:e≠0)
    let s:=j+1
    let B:=arity s
    have dpos:0<decrement s:=by
      have hs : 1≤s := by dsimp [s]; omega
      have hd : 1≤decrement s := decrement_at_least hs (by omega)
      omega
    have dcap:decrement s≤s:=Nat.min_le_left _ _
    have childIndex:s-decrement s≤j:=by dsimp [s] at *;omega
    have arityCap:B≤2^s:=Nat.pow_le_pow_right (by decide) dcap
    let child (i:Nat):=if h:i<B then (kids ⟨i,h⟩).elapsed else 0
    have point (i:Nat)(il:i<B):child i≤texConcreteEarlyEpochRootCap C j:=by
      simp only [child,dite_eq_left il]
      exact (ih ⟨i,il⟩).trans (texConcreteEarlyEpochRootCapMonotone C _ _ childIndex)
    have sum:clockSum child B≤B*texConcreteEarlyEpochRootCap C j:=clockSum_const_bound child B _ point
    have children:clockSum child B≤2^s*texConcreteEarlyEpochRootCap C j:=
      sum.trans (Nat.mul_le_mul_right _ arityCap)
    have fail:(if failed then B*2^s else 0)≤2^s*2^s:=by
      cases failed
      · simp
      · exact Nat.mul_le_mul_right _ arityCap
    have cost:C*(2^s+if failed then B*2^s else 0)≤C*(2^s+2^s*2^s):=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left fail _)
    change v-u≤2^s*texConcreteEarlyEpochRootCap C j+C*(2^s+2^s*2^s)
    exact localClock.trans (Nat.add_le_add children cost)

end TwoTapes.Schedule
