module
public import WindowTexOriginalActualNestedFrameSpace
public import WindowTexLiteralAllocatorScaleCost
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Physical grants for the next genuine late slot, uniformly at each
actual allocated index. From the original rectangular leases and
the original nested-frame geometry, every paid stage, short paint,
counter, caller cell, record and retained writer address is owned.
No next configuration, child receipt or future source is a premise. -/
theorem texActualLateSlotRectangleGrantsMaterial
    (A1 Bp Bc B0 ALo Aj:Int) (s L m e u slots j K blocks:Nat)
    (mp:0<m) (arity:2≤slots) (scale:L=slots*m) (sLe:s≤L)
    (live:j<slots) (room:8≤K) (eLe:e≤m) (up:0<u)
    (layout:Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m))
    (aLayout:Aj=A1+Int.ofNat (j*(K*m)))
    (align:B0+Int.ofNat (m-1)=Bc-2)
    (high:ALo+Int.ofNat (u-1)=Bc-2)
    (shortLo:Bp≤B0) (separate:Bp+Int.ofNat s+Int.ofNat (4*L)<ALo)
    (ownsA ownsB writesA writesB:Int → Prop)
    (aRect:∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z)
    (bRect:∀ z,Bp≤z → z<Bp+Int.ofNat ((blocks+15)*L) → ownsB z∧writesB z) :
    let maxA:=A1+Int.ofNat (K*L)-1
    let maxB:=Bc-2
    let grant:=fun z=>writesA z∨writesB z
    (A1≤Aj∧Aj+Int.ofNat (K*m)≤A1+Int.ofNat (K*L)) ∧
    (Bp<Bc-1∧Bc+Int.ofNat ((blocks+15)*m)≤Bp+Int.ofNat ((blocks+15)*L)) ∧
    (∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) → ownsA z) ∧
    (∀ i≤4*m,ownsA (Aj+Int.ofNat i)∧grant (Aj+Int.ofNat i)) ∧
    (∀ i<K*m,ownsA (Aj+Int.ofNat i)∧grant (Aj+Int.ofNat i)) ∧
    (∀ i≤2,ownsB (Bc-2+Int.ofNat i)) ∧
    (∀ i≤e,ownsB (Bc+Int.ofNat i)∧writesB (Bc+Int.ofNat i)) ∧
    (∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i)∧writesB ((Bc+Int.ofNat e)+Int.ofNat i)) ∧
    (ownsB (Bc-1)∧writesB (Bc-1)) ∧
    (∀ z,Bp≤z → z≤Bc-2 → ownsB z) ∧
    (∀ i≤s+4*L,ownsB (Bp+Int.ofNat i)∧writesB (Bp+Int.ofNat i)) ∧
    ownsB Bc ∧
    (∀ i≤2,ownsB (Bc-Int.ofNat i)) ∧
    (∀ i<m,ownsB (B0+Int.ofNat i)) ∧
    (∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → ownsB z) ∧
    (∀ i<u,ownsB (ALo+Int.ofNat i)∧writesB (ALo+Int.ofNat i)) ∧
    (∀ i<slots,∀ t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t))) ∧
    (A1≤Aj∧Aj≤maxA) ∧ (Bp≤ALo∧ALo≤maxB) ∧
    (∀ z,A1≤z → z≤maxA → ownsA z) ∧
    (∀ z,Bp≤z → z≤maxB → ownsB z) ∧
    (∀ i≤e,ownsB (Bc+Int.ofNat e-Int.ofNat i)) := by
  intro maxA maxB grant
  obtain ⟨aLo,aHi,bLo,bHi,_opLo,_opHi,_⟩:=texOriginalActualNestedFrameSpace A1 Bp Bc Aj s L m slots j K blocks mp arity scale sLe live room layout aLayout
  have width:8*m≤K*m:=Nat.mul_le_mul_right m room
  have bm:8*m≤(blocks+15)*m:=Nat.mul_le_mul_right m (by omega)
  have castA:Int.ofNat (8*m)≤Int.ofNat (K*m):=Int.ofNat_le.mpr width
  have castB:Int.ofNat (8*m)≤Int.ofNat ((blocks+15)*m):=Int.ofNat_le.mpr bm
  have four:Int.ofNat (4*m)<Int.ofNat (8*m):=Int.ofNat_lt.mpr (by omega)
  have childRoom:0<Int.ofNat ((blocks+15)*m):=Int.ofNat_lt.mpr (Nat.mul_pos (by omega) mp)
  have bUpper:Bc<Bp+Int.ofNat ((blocks+15)*L):=by omega
  have aWidth:0<Int.ofNat (K*m):=Int.ofNat_lt.mpr (Nat.mul_pos (by omega) mp)
  have arithLo:ALo≤Bc-2:=by simp only [Int.ofNat_eq_natCast] at *; omega
  have arithLeft:Bp≤ALo:=by simp only [Int.ofNat_eq_natCast] at *; omega
  have aSlot (i:Nat)(hi:i<K*m):ownsA (Aj+Int.ofNat i)∧grant (Aj+Int.ofNat i) := by
    have cast:Int.ofNat i<Int.ofNat (K*m):=Int.ofNat_lt.mpr hi
    have h:=aRect (Aj+Int.ofNat i) (by simp only [Int.ofNat_eq_natCast] at *; omega) (by omega)
    exact ⟨h.1,Or.inl h.2⟩
  have bCell (z:Int)(lo:Bp≤z)(hi:z≤Bc):ownsB z∧writesB z:=bRect z lo (by omega)
  have childCell (i:Nat)(hi:i<8*m):ownsB (Bc+Int.ofNat i)∧writesB (Bc+Int.ofNat i):=by
    have cast:Int.ofNat i<Int.ofNat (8*m):=Int.ofNat_lt.mpr hi
    exact bRect _ (by simp only [Int.ofNat_eq_natCast] at *; omega) (by omega)
  have parentCell (i:Nat)(hi:i≤s+4*L):ownsB (Bp+Int.ofNat i)∧writesB (Bp+Int.ofNat i):=by
    have cast:Int.ofNat i≤Int.ofNat (s+4*L):=Int.ofNat_le.mpr hi
    have sumCast:Int.ofNat (s+4*L)=Int.ofNat s+Int.ofNat (4*L):=(Int.ofNat_add_ofNat _ _).symm
    rw [sumCast] at cast
    exact bCell _ (by simp only [Int.ofNat_eq_natCast] at *; omega) (by omega)
  refine ⟨⟨aLo,aHi⟩,⟨bLo,bHi⟩,?_,?_,aSlot,?_,?_,?_,?_,?_,parentCell,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z lo hi
    exact (aRect z (by omega) (by omega)).1
  · intro i hi
    exact aSlot i (by omega)
  · intro i hi
    have bound:Int.ofNat i≤2:=Int.ofNat_le.mpr hi
    exact (bCell _ (by simp only [Int.ofNat_eq_natCast] at *; omega) (by omega)).1
  · intro i hi
    exact childCell i (by omega)
  · intro i hi
    have same:Bc+Int.ofNat e+Int.ofNat i=Bc+Int.ofNat (e+i):=calc
      _=Bc+(Int.ofNat e+Int.ofNat i):=Int.add_assoc _ _ _
      _=_:=congrArg (fun z:Int=>Bc+z) (Int.ofNat_add_ofNat e i)
    rw [same]
    exact childCell (e+i) (by omega)
  · exact bCell _ (by omega) (by omega)
  · intro z lo hi
    exact (bCell z lo (by omega)).1
  · exact (bCell Bc (by omega) le_rfl).1
  · intro i hi
    have bound:Int.ofNat i≤2:=Int.ofNat_le.mpr hi
    exact (bCell _ (by omega) (by simp only [Int.ofNat_eq_natCast] at *; omega)).1
  · intro i hi
    have bound:Int.ofNat i≤Int.ofNat (m-1):=Int.ofNat_le.mpr (by omega)
    exact (bCell _ (by simp only [Int.ofNat_eq_natCast] at *; omega) (by omega)).1
  · intro z lo hi
    exact (bCell z (by simp only [Int.ofNat_eq_natCast] at *; omega) (by omega)).1
  · intro i hi
    have bound:Int.ofNat i≤Int.ofNat (u-1):=Int.ofNat_le.mpr (by omega)
    exact bCell _ (by simp only [Int.ofNat_eq_natCast] at *; omega) (by omega)
  · intro i hi t ht
    have hab:=Nat.mul_le_mul_right (K*m) (Nat.succ_le_of_lt hi)
    have all:slots*(K*m)=K*L:=by rw [scale]; ac_rfl
    have bound:i*(K*m)+t<K*L:=by rw [Nat.succ_mul,all] at hab; omega
    have cast:Int.ofNat (i*(K*m)+t)<Int.ofNat (K*L):=Int.ofNat_lt.mpr bound
    exact (aRect _ (by simp only [Int.ofNat_eq_natCast] at *; omega) (by omega)).1
  · exact ⟨aLo,by dsimp [maxA]; simp only [Int.ofNat_eq_natCast] at *; omega⟩
  · exact ⟨arithLeft,arithLo⟩
  · intro z lo hi
    exact (aRect z lo (by dsimp [maxA] at hi; simp only [Int.ofNat_eq_natCast] at *; omega)).1
  · intro z lo hi
    exact (bCell z lo (by dsimp [maxB] at hi; simp only [Int.ofNat_eq_natCast] at *; omega)).1
  · intro i hi
    have cast:Int.ofNat i≤Int.ofNat e:=Int.ofNat_le.mpr hi
    have eCast:Int.ofNat e<Int.ofNat (8*m):=Int.ofNat_lt.mpr (by omega)
    exact (bRect _ (by omega) (by simp only [Int.ofNat_eq_natCast] at *; omega)).1
end TwoTapes.Physical.Preparation
