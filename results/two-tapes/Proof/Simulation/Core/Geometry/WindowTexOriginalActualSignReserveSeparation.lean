module
public import WindowTexOriginalActualSignReserveInlet
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The manuscript's parent-only signs have actual reserved
physical cells in the once-fixed enlarged local arena. This does
not increase the alphabet: each sign uses the distinct nonlogical
guide bit at its own cell, never a logical window seek marker.
The cells lie strictly after W+8m, before both the true short
ruler and reverse arithmetic interval, and below the child. -/
theorem texOriginalActualSignReserveSeparation (W : Int) (n m k u j : Nat)
    (mp : 0<m) (fixed : 10+k≤n) (lane : j<k) (up : 0<u) (uScale : u≤2*m) :
    let S := W+Int.ofNat (8*m+1+j)
    let B0 := W+Int.ofNat ((n+1)*m-1)
    let Bc := W+Int.ofNat ((n+2)*m)
    let ALo := Bc-2-Int.ofNat (u-1)
    W+Int.ofNat (8*m)<S ∧ S<B0 ∧ S<ALo ∧ S<Bc-1 := by
  intro S B0 Bc ALo
  have grow : (10+k)*m≤n*m := Nat.mul_le_mul_right _ fixed
  have kk : k≤k*m := by
    have h := Nat.mul_le_mul_left k (Nat.succ_le_of_lt mp)
    simpa using h
  rw [Nat.add_mul] at grow
  have small : 8*m+1+j<n*m-1 := by omega
  have nPos : 0<n := by omega
  have smallCast : Int.ofNat (8*m+1+j)<Int.ofNat (n*m-1) := Int.ofNat_lt.mpr small
  have beforeB0 : Int.ofNat (n*m-1)≤Int.ofNat ((n+1)*m-1) :=
    Int.ofNat_le.mpr (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.le_succ n)) _)
  have expand : (n+2)*m=n*m+2*m := Nat.add_mul n 2 m
  have nz : 0<n*m := Nat.mul_pos nPos mp
  have width : Int.ofNat ((n+2)*m)-Int.ofNat (u-1)-2≥Int.ofNat (n*m-1) := by
    change (((n+2)*m:Nat):Int)-((u-1:Nat):Int)-2≥((n*m-1:Nat):Int)
    omega
  have final : Int.ofNat (n*m-1)≤Int.ofNat ((n+2)*m)-1 := by
    change ((n*m-1:Nat):Int)≤(((n+2)*m:Nat):Int)-1
    omega
  have above : Int.ofNat (8*m)<Int.ofNat (8*m+1+j) := Int.ofNat_lt.mpr (by omega)
  simp only [Int.ofNat_eq_natCast] at smallCast beforeB0 width final above
  change W+((8*m:Nat):Int)<W+((8*m+1+j:Nat):Int) ∧
    W+((8*m+1+j:Nat):Int)<W+(((n+1)*m-1:Nat):Int) ∧
    W+((8*m+1+j:Nat):Int)<W+(((n+2)*m:Nat):Int)-2-((u-1:Nat):Int) ∧
    W+((8*m+1+j:Nat):Int)<W+(((n+2)*m:Nat):Int)-1
  omega

theorem texOriginalActualSignReserveDistinct (W : Int) (m i j : Nat) :
    W+Int.ofNat (8*m+1+i)=W+Int.ofNat (8*m+1+j) → i=j := by
  intro eq
  change W+((8*m+1+i:Nat):Int)=W+((8*m+1+j:Nat):Int) at eq
  omega

end TwoTapes.Physical.Preparation
