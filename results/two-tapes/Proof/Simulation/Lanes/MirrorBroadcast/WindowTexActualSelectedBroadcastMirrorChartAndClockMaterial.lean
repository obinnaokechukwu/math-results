module
public import WindowTexActualSelectedFirstReflect36Material
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The real selected B prefix reader for the broadcast bank,
not a detached supplied sequence of validity digits. -/
def texActualSelectedBroadcastMirrorPrefixMaterial {p b r k g : Nat}
    (hg : 0<r) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (w : Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) : Bool :=
  (@texSharedWindowLaneWord p (TexFixedArithRaw b) k g hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) lane).2

/-- Exact native reflected B validity and ruler output from
Reflect36 supplies the signed leftward broadcast chart at the
attained same B high. No new B marker or arbitrary template. -/
theorem texActualSelectedBroadcastMirrorChartMaterial {p b r k g : Nat}
    (hg : 0<r) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g)
    (B0 high : Int) (m used : Nat) (mp : 0<m)
    (pose : high=B0+Int.ofNat (m-1))
    (tape : Int→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (ink : ∀ i<m,let w:=tape (B0+Int.ofNat (m-1-i))
      @texSharedWindowLaneWord p (TexFixedArithRaw b) k g hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) lane=(filler,decide (i<used)) ∧
      rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i=0) ∧
      rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i+1=m)) :
    ∀ i<m,let w:=tape (signedRulerAddress high .left i)
      texActualSelectedBroadcastMirrorPrefixMaterial hg hp hd hh hr E lane w=decide (i<used) ∧
      rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i=0) ∧
      rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i+1=m) := by
  intro i hi
  have le : i≤m-1 := by omega
  have addr : signedRulerAddress high .left i=B0+Int.ofNat (m-1-i) := by
    rw [pose]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul,Int.ofNat_eq_natCast,Int.natCast_sub le]
    omega
  rw [addr]
  have field:=ink i hi
  exact ⟨congrArg Prod.snd field.1,field.2.1,field.2.2⟩

/-- Exact original ten-state broadcast bill at the genuine
dyadic tile geometry. Ordinary N=slots−2 includes N=0.
The actual sentinel test and final crossing are charged. -/
theorem texActualSelectedBroadcast10ClockCapMaterial (K m N L : Nat)
    (mp : 0<m) (layout : L=(N+2)*m) :
    N*(K*m+m+3)+1+((N+1)*(K*m)+1+K*m+1)≤(2*K+4)*L := by
  have room : N+1≤N+2 := by omega
  have kl : (N+2)*(K*m)=K*L := by rw [layout]; ac_rfl
  have widthBound := Nat.mul_le_mul_right (K*m) room
  rw [kl] at widthBound
  have oldWidth : N*(K*m)+K*m≤K*L := by
    have eq : (N+1)*(K*m)=N*(K*m)+K*m := Nat.succ_mul N (K*m)
    rw [←eq]
    exact widthBound
  have mBound : N*m≤L := by rw [layout]; exact Nat.mul_le_mul_right m (by omega)
  have countBound : N+1≤L := by
    have h : (N+2)*1≤(N+2)*m := Nat.mul_le_mul_left _ mp
    rw [Nat.mul_one,←layout] at h
    omega
  have expand : N*(K*m+m+3)=N*(K*m)+N*m+N*3 := by rw [Nat.mul_add,Nat.mul_add]
  have target : (2*K+4)*L=2*(K*L)+4*L := by rw [Nat.add_mul,Nat.mul_assoc]
  rw [expand,target]
  omega

end TwoTapes.Physical.Preparation
