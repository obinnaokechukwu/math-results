module
public import WindowTexActualEnlargedLocalArenaGeometryMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Physical enlarged original sign reserve: true I1 B rectangle
authorizes every actual mirror/W/sign scan and final selected
sign write. The exact original paid sign clock is charged with
physical blocks n=k+10, not the logical lane count substituted
for the arena width. All lane j ranges remain logical. -/
theorem texActualEnlargedFirstSignGrantsAndClockMaterial
    (Bp : Int) (k K s u m L j : Nat)
    (kp : 0<k) (lane : j<k) (mp : 0<m) (up : 0<u) (uScale : u≤2*m)
    (two : 2*m≤L) (header : s+1≤L)
    (ownsB writesB : Int→Prop) :
    let n:=k+10
    let S:=n+15
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let Bc:=W+Int.ofNat ((n+2)*m)
    let mirror:=Bc-2
    let sign:=W+Int.ofNat (8*m+1+j)
    let d:=1+((mirror-1)-W).toNat+1+(6*m+1)
    let e:=m+m+(m+m)+(j+1)
    let paid:=d+e+1
    (∀ z,Bp≤z→z<Bp+Int.ofNat (S*L) → ownsB z∧writesB z) →
    W+Int.ofNat (6*m)<mirror ∧
    (∀ z,W≤z→z≤mirror → ownsB z) ∧
    (∀ i≤2*m+j+1,ownsB (W+Int.ofNat (6*m)+Int.ofNat i)) ∧
    writesB sign ∧ paid=(n+12)*m+j+2 ∧ paid≤(n+k+13)*L := by
  intro n S W Bc mirror sign d e paid rect
  have geo:=texActualEnlargedLocalArenaGeometryMaterial Bp k K s u m L j kp lane mp up uScale two header
  have mirrorRoom : W+Int.ofNat (6*m)<mirror := geo.2.1
  have signBelow : sign<Bc-1 := geo.2.2.2.2.2.1
  have endRect : Bc+Int.ofNat (S*m)≤Bp+Int.ofNat (S*L) := geo.2.2.2.2.2.2.1
  have posSpan : 0<S*m := Nat.mul_pos (by dsimp [S,n]; omega) mp
  have top : Bc<Bp+Int.ofNat (S*L) := by
    have cast : (0:Int)<Int.ofNat (S*m) := Int.ofNat_lt.mpr posSpan
    omega
  have wLow : Bp≤W := by
    dsimp [W]
    have hs : 0≤Int.ofNat s := Int.ofNat_le.mpr (Nat.zero_le _)
    have hL : 0≤Int.ofNat (4*L+1) := Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  have signLow : Bp≤sign := by
    dsimp [sign]
    have h : 0≤Int.ofNat (8*m+1+j) := Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  have span : ((mirror-1)-W).toNat=(n+2)*m-3 := by
    have nn : 3≤(n+2)*m := by
      have h:=Nat.mul_le_mul_right m (show 3≤n+2 by dsimp [n]; omega)
      omega
    have exactCast : (mirror-1)-W=Int.ofNat ((n+2)*m-3) := by
      have castSub : Int.ofNat ((n+2)*m-3)=Int.ofNat ((n+2)*m)-3 := Int.natCast_sub nn
      change W+Int.ofNat ((n+2)*m)-2-1-W=Int.ofNat ((n+2)*m-3)
      rw [castSub]
      omega
    rw [exactCast]
    rfl
  have clock : paid=(n+12)*m+j+2 := by
    dsimp [paid,d,e]
    rw [span]
    have nn : 3≤(n+2)*m := by
      have h:=Nat.mul_le_mul_right m (show 3≤n+2 by dsimp [n]; omega)
      omega
    have mul : (n+12)*m=(n+2)*m+10*m := by
      rw [show n+12=n+2+10 by omega,Nat.add_mul]
    rw [mul]
    omega
  refine ⟨mirrorRoom,?_,?_,(rect sign signLow (by omega)).2,clock,?_⟩
  · intro z lo hi
    exact (rect z (wLow.trans lo) (by dsimp [mirror] at hi; omega)).1
  · intro i hi
    let z:=W+Int.ofNat (6*m)+Int.ofNat i
    have low : Bp≤z := by
      dsimp [z]
      have h1 : 0≤Int.ofNat (6*m) := Int.ofNat_le.mpr (Nat.zero_le _)
      have h2 : 0≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le _)
      omega
    have within : z≤sign := by
      dsimp [z,sign]
      have h : 6*m+i≤8*m+1+j := by omega
      have hc : Int.ofNat (6*m+i)≤Int.ofNat (8*m+1+j) := Int.ofNat_le.mpr h
      have castEq : Int.ofNat (6*m+i)=Int.ofNat (6*m)+Int.ofNat i := Int.natCast_add _ _
      rw [castEq] at hc
      rw [Int.add_assoc]
      exact Int.add_le_add_left hc W
    exact (rect z low (by omega)).1
  · rw [clock]
    have hL : 1≤L := by omega
    have first : (n+12)*m≤(n+12)*L := Nat.mul_le_mul_left _ (by omega)
    have second : j+2≤(k+1)*L := le_trans (by omega : j+2≤k+1)
      (by have h:=Nat.mul_le_mul_left (k+1) hL; simpa only [Nat.mul_one] using h)
    calc
      (n+12)*m+j+2≤(n+12)*L+(k+1)*L := by omega
      _=((n+12)+(k+1))*L := (Nat.add_mul (n+12) (k+1) L).symm
      _=(n+k+13)*L := congrArg (fun z : Nat=>z*L) (by omega)

end TwoTapes.Physical.Preparation
