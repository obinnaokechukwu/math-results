module
public import WindowTexActualSelectedFirstStageFrameLeaseMaterial
public import WindowTexOriginalActualNestedFrameSpace
public import WindowTexActualSelectedArithmeticScaleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- All actual first-child physical stage and branch leases follow
from the manuscript's fixed parent rectangle. The caller-code cell
is in the parent; the true child header, deposited record and rewind
are in its disjoint smaller half-open B rectangle. No future run,
independent child ownership or assumed space certificate. -/
theorem texActualSelectedFirstIngressChildFrameLeasesMaterial (s k K : Nat) (positive : 0<s) (room : 8≤K)
    (A1 Bp : Int) (ownsA ownsB writesA writesB : Int→Prop) :
    let L:=2^s
    let e:=texShortExponent s
    let _u:=texShortScale s
    let m:=2^e
    let B0:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((k+1)*m-1))
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m)
    let SB:=k+15
    (s+4*L+1+(k+2)*m≤SB*L) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat (SB*L) → ownsB z∧writesB z) →
    (0<m ∧ m≤L ∧ B0+Int.ofNat (m-1)=Bc-2 ∧ Bp≤Bc-2 ∧
      (∀ i≤4*m,ownsA (A1+Int.ofNat i)∧writesA (A1+Int.ofNat i)) ∧
      (∀ i<m,ownsB (B0+Int.ofNat i)) ∧
      (∀ z,Bp≤z → z≤Bc-2 → ownsB z) ∧
      (∀ i≤s,ownsB (Bp+Int.ofNat i)) ∧
      ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i)) ∧
    (ownsB (Bc-1) ∧ writesB (Bc-1)) ∧
    (∀ i≤e,ownsB (Bc+Int.ofNat i) ∧ writesB (Bc+Int.ofNat i)) ∧
    (∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i) ∧ writesB ((Bc+Int.ofNat e)+Int.ofNat i)) ∧
    ∀ i≤e,ownsB ((Bc+Int.ofNat e)-Int.ofNat i) := by
  intro L e u m B0 Bc SB bRoom aRect bRect
  have stage:=texActualSelectedFirstStageFrameLeaseMaterial s k K SB positive room A1 Bp
    ownsA ownsB writesA writesB bRoom aRect bRect
  refine ⟨stage,?_⟩
  obtain ⟨uPos,_,sum,_,_,_⟩:=texActualSelectedArithmeticScale s positive
  have mp : 0<m := Nat.two_pow_pos _
  have eBound : e<m := Nat.lt_two_pow_self
  have bPos : 2≤2^u := by
    have h : 2^1≤2^u := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤u)
    exact h
  have scale : L=2^u*m := by
    change 2^s=2^u*2^e
    rw [←Nat.pow_add,sum]
  have sLe : s≤L := Nat.lt_two_pow_self.le
  have nest:=texOriginalActualNestedFrameSpace A1 Bp Bc A1 s L m (2^u) 0 K k mp bPos scale sLe
    (by omega) room rfl (by simp)
  obtain ⟨alo,ahi,blo,bhi,_,_,_⟩:=nest
  obtain ⟨_,childB,caller⟩:=texOriginalActualNestedFrameGrants A1 Bp A1 Bc L m K SB
    ⟨alo,ahi⟩ ⟨blo,bhi⟩ ownsA ownsB writesA writesB aRect bRect
  have five : 5*m≤SB*m := Nat.mul_le_mul_right m (by dsimp [SB]; omega)
  have cap (i : Nat) (hi : i≤e+4*m) : i<SB*m := by omega
  have access (i : Nat) (hi : i≤e+4*m) :
      ownsB (Bc+Int.ofNat i)∧writesB (Bc+Int.ofNat i) := by
    apply childB
    · have nonneg : (0:Int)≤(i:Int) := Int.natCast_nonneg i
      change Bc≤Bc+(i:Int)
      omega
    · have bound : (i:Int)<((SB*m:Nat):Int) := Int.ofNat_lt.mpr (cap i hi)
      change Bc+(i:Int)<Bc+((SB*m:Nat):Int)
      omega
  refine ⟨caller mp (by dsimp [SB]; omega),?_,?_,?_⟩
  · intro i hi
    exact access i (by omega)
  · intro i hi
    have addr : Bc+Int.ofNat (e+i)=(Bc+Int.ofNat e)+Int.ofNat i := by
      change Bc+((e+i:Nat):Int)=Bc+(e:Int)+(i:Int)
      calc
        Bc+((e+i:Nat):Int)=Bc+((e:Int)+(i:Int)) :=
          congrArg (fun z : Int=>Bc+z) (Int.natCast_add e i)
        _=Bc+(e:Int)+(i:Int) := (Int.add_assoc Bc (e:Int) (i:Int)).symm
    rw [←addr]
    exact access (e+i) (by omega)
  · intro i hi
    have addr : (Bc+Int.ofNat e)-Int.ofNat i=Bc+Int.ofNat (e-i) := by
      change Bc+(e:Int)-(i:Int)=Bc+((e-i:Nat):Int)
      rw [Int.natCast_sub hi]
      omega
    rw [addr]
    exact (access (e-i) (by omega)).1

end TwoTapes.Physical.Preparation
