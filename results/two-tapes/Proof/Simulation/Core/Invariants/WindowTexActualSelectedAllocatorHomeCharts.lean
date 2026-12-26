module
public import WindowTexActualSelectedAllocatorPaintedReadback
public import WindowTexActualSelectedAllocatorProtectedFields
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuine painted navigation slots tile the whole selected A
frame. Their physical A1 bit is unique over the actual complete
allocator corridor; no separate initial home chart is assumed. -/
theorem texActualSelectedAllocatorAHomeChart {q a b r : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (K m slots L : Nat) (kPos : 0<K) (mPos : 0<m) (lPos : 0<L)
    (width : slots*(K*m)=K*L)
    (seed : Configuration 6 (TexSelectedAllocatorFullA r a) b)
    (x : Configuration q (TexSelectedAllocatorFullA r a) b)
    (painted : TexFrameSlotsActualPaintedGuides K m
      (texSelectedAllocatorNavPut ha0 hN hw ha hA hr true)
      (texSelectedAllocatorNavPut ha0 hN hw ha hA hr false) seed slots x) :
    ∀ z,seed.headA≤z → z≤seed.headA+Int.ofNat (K*L-1) →
      texSelectedAllocatorRawOrigin ha0 (texSelectedAllocatorNavRead hN hw ha hA hr (x.tapeA z))=decide (z=seed.headA) := by
  intro z left right
  let i:=(z-seed.headA).toNat
  let j:=i/(K*m)
  let t:=i%(K*m)
  have dPos : 0<K*m := Nat.mul_pos kPos mPos
  have framePos : 0<K*L := Nat.mul_pos kPos lPos
  have addr : seed.headA+Int.ofNat i=z := by dsimp [i]; omega
  have ilt : i<K*L := by
    simp only [Int.ofNat_eq_natCast] at addr right
    omega
  have jlt : j<slots := (Nat.div_lt_iff_lt_mul dPos).2 (by rw [width]; exact ilt)
  have tlt : t<K*m := Nat.mod_lt i dPos
  have split : j*(K*m)+t=i := by
    calc
      j*(K*m)+t=(K*m)*j+t := congrArg (fun v : Nat=>v+t) (Nat.mul_comm j (K*m))
      _=i := Nat.div_add_mod i (K*m)
  have read := (texActualSelectedAllocatorPaintedReadback ha0 hN hw ha hA hr K m slots seed x painted j jlt t tlt).2.2.1
  change texSelectedAllocatorRawOrigin ha0
    (texSelectedAllocatorNavRead hN hw ha hA hr (x.tapeA (seed.headA+Int.ofNat (j*(K*m)+t))))=
      (decide (j=0)&&decide (t=0)) at read
  rw [split,addr] at read
  rw [read]
  by_cases home : z=seed.headA
  · have i0 : i=0 := by simp [i,home]
    have j0 : j=0 := by simp [j,i0]
    have t0 : t=0 := by simp [t,i0]
    simp [home,j0,t0]
  · by_cases j0 : j=0
    · have tne : t≠0 := by
        intro t0
        have i0 : i=0 := by rw [j0,t0,Nat.zero_mul,Nat.zero_add] at split; exact split.symm
        apply home
        rw [i0] at addr
        exact ((Int.add_zero seed.headA).symm.trans addr).symm
      simp [home,j0,tne]
    · simp [home,j0]

/-- Actual raw Bp bit (the retained two-way payload under the
arithmetic layers), preserved by the selected allocator's actual
old-word projection. This does not assert uniqueness before the
actual Bp-producing phase. -/
def texActualSelectedAllocatorBpRead {b p : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (x : Fin (TexFixedArithFullB p b)) : Bool :=
  decide (stationarySlotPayload (by decide : 0<2)
    (consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret x))=(1:Fin 2))

theorem texActualSelectedAllocatorBpHeld {b p : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (x y : Fin (TexFixedArithFullB p b))
    (held : (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret).oldWord x=
      (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret).oldWord y) :
    texActualSelectedAllocatorBpRead h0 hc hb hp hB hbody hret x=
      texActualSelectedAllocatorBpRead h0 hc hb hp hB hbody hret y := by
  obtain ⟨_,_,_,_,_,_,deep,_⟩:=texActualSelectedAllocatorProtectedBFields h0 hc hb hp hB hbody hret x y held
  unfold texActualSelectedAllocatorBpRead
  rw [deep]

end TwoTapes.Physical.Preparation
