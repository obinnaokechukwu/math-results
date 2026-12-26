module
public import WindowTexOriginalActualStationaryEdgeAuthor
public import WindowGeneralTaggedSeek
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Retire the actual initial stationary-right cue only after its
final preparation use. From a real inlet inside the stationary
record, seek its true high on B with A parked, then clear that
physical digit in one paid row. All logical records/entering
marks and original physical words are unchanged. -/
theorem texOriginalActualStationaryHighCueRetires {a b r k : Nat}
    (D : (Fin (k+1) → Bool)≃Fin r) (hr : 0<r)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (D0 : Int) (L : Nat) (inside : D0≤c.headB ∧ c.headB≤D0+Int.ofNat (4*L))
    (chart : ∀ z,D0≤z → z≤D0+Int.ofNat (4*L) →
      texEpochLaneGuideRead D hr (c.tapeB z) (Fin.last k)=decide (z=D0+Int.ofNat (4*L)))
    (ownsA ownsB writesB : Int → Prop) (park : ownsA c.headA)
    (lease : ∀ z,D0≤z → z≤D0+Int.ofNat (4*L) → ownsB z)
    (grant : writesB (D0+Int.ofNat (4*L))) :
    let high := D0+Int.ofNat (4*L)
    let read := fun w=>texEpochLaneGuideRead D hr w (Fin.last k)
    let seek := taggedSeekTable .b .forward (fun _ : Fin a=>false) read
    let erase := texOriginalActualStationaryEdgeTable D hr false
    let T := phaseSpliceTable seek erase (1:Fin 2) (0:Fin 2)
    let d := (high-c.headB).toNat+1
    let R := run T (phaseSpliceOldCfg 2 c)
    let out := R (d+1)
    (∀ t<d+1,(R t).state≠phaseSpliceNewMode 2 (1:Fin 2)) ∧
    out.state=phaseSpliceNewMode 2 (1:Fin 2) ∧ out.headA=c.headA ∧ out.headB=high ∧ out.tapeA=c.tapeA ∧
    (∀ z,D0≤z → z≤high → read (out.tapeB z)=false) ∧
    (∀ z,z≠high → out.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,j≠Fin.last k → texEpochLaneGuideRead D hr (out.tapeB z) j=texEpochLaneGuideRead D hr (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hr (out.tapeB z)=texEpochRecordLeftRead hr (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hr) (out.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hr) (c.tapeB z)) ∧
    (∀ t≤d+1,ownsA (R t).headA ∧ ownsB (R t).headB) ∧ d+1≤4*L+2 := by
  intro high read seek erase T d R out
  have dp : 0<d := Nat.succ_pos _
  have cast : Int.ofNat (high-c.headB).toNat=high-c.headB := Int.toNat_of_nonneg (Int.sub_nonneg.mpr inside.2)
  have coord (i : Nat) : SeekSide.b.bColumn .forward c.headB i=c.headB+Int.ofNat i := rfl
  have points (i : Nat) (hi : i<d) : D0≤SeekSide.b.bColumn .forward c.headB i ∧
      SeekSide.b.bColumn .forward c.headB i≤high := by
    rw [coord]
    have cap : Int.ofNat i≤Int.ofNat (high-c.headB).toNat := Int.ofNat_le.mpr (by dsimp [d] at hi; omega)
    rw [cast] at cap
    have nn : 0≤Int.ofNat i := Int.natCast_nonneg _
    omega
  have sees (i : Nat) (hi : i<d) :
      seekSees .b (fun _ : Fin a=>false) read
        (c.tapeA (SeekSide.b.aColumn .forward c.headA i))
        (c.tapeB (SeekSide.b.bColumn .forward c.headB i))=decide (i+1=d) := by
    change texEpochLaneGuideRead D hr (c.tapeB (SeekSide.b.bColumn .forward c.headB i)) (Fin.last k)=_
    rw [chart _ (points i hi).1 (points i hi).2]
    apply decide_eq_decide.mpr
    rw [coord]
    constructor
    · intro h
      have rawEq : Int.ofNat i=Int.ofNat (high-c.headB).toNat := by rw [cast]; omega
      have same : i=(high-c.headB).toNat := Int.ofNat_inj.mp rawEq
      rw [same]
    · intro h
      have same : i=(high-c.headB).toNat := by dsimp [d] at h; omega
      rw [same,cast]
      omega
  obtain ⟨trace,earlier,hit⟩ := runTaggedSeek .b .forward (fun _ : Fin a=>false) read c d dp entry
    sees ownsA ownsB (fun _ _=>park) (fun i hi=>lease _ (points i hi).1 (points i hi).2)
  have atHigh : run seek c d=⟨1,c.tapeA,c.tapeB,c.headA,high⟩ := by
    have h := trace d le_rfl
    have bHead := h.2.2.1
    rw [Nat.min_eq_right (Nat.sub_le _ _),coord,show d-1=(high-c.headB).toNat by dsimp [d],cast] at bHead
    have bHome : (run seek c d).headB=high := by
      change (run seek c d).headB=c.headB+(high-c.headB) at bHead
      omega
    let z := run seek c d
    have eta : z=⟨z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ := by cases z; rfl
    change z=_
    rw [eta,hit,h.2.2.2.1,h.2.2.2.2.1,h.2.1,bHome]
    rfl
  let x : Configuration 2 a (TexEpochRecordGuideSize r*b) := ⟨0,c.tapeA,c.tapeB,c.headA,high⟩
  have xExact : phaseSpliceView (0:Fin 2) (run seek c d)=x := by rw [atHigh]; rfl
  have first (t : Nat) (ht : t<d) : (run seek c t).state≠1 := by rw [earlier t ht]; decide
  obtain ⟨held,post⟩ := runPhaseSpliceAtFirst seek erase (1:Fin 2) (0:Fin 2) c d hit first
  have heldExact (t : Nat) (hi:t≤d) : R t=phaseSpliceOldCfg 2 (run seek c t) := held t hi
  have final : out=phaseSpliceNewCfg 2 (run erase x 1) := by
    have h := post 0
    rw [xExact] at h
    exact h
  obtain ⟨mode,aa,bb,ta,cleared,outside,other,leftHeld,rawHeld,visits⟩ :=
    texOriginalActualStationaryEdgeOnePaid D hr false x rfl ownsA ownsB writesB park
      (lease high (by dsimp [high]; omega) le_rfl) grant
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht eq
    have before : t≤d := by omega
    rw [heldExact t before] at eq
    have v := congrArg Fin.val eq
    change (run seek c t).state.val=3 at v
    have lim := (run seek c t).state.isLt
    omega
  · rw [final]; exact congrArg (phaseSpliceNewMode 2) mode
  · rw [final]; exact aa
  · rw [final]; exact bb
  · rw [final]; exact ta
  · intro z hz hhi
    rw [final]
    by_cases eq : z=high
    · rw [eq]; exact cleared
    · have same := outside z eq
      change (run erase x 1).tapeB z=c.tapeB z at same
      change texEpochLaneGuideRead D hr ((run erase x 1).tapeB z) (Fin.last k)=false
      rw [same,chart z hz hhi,decide_eq_false eq]
  · intro z hz
    rw [final]; exact outside z hz
  · intro z j hj
    rw [final]; exact other z j hj
  · intro z
    rw [final]; exact leftHeld z
  · intro z
    rw [final]; exact rawHeld z
  · intro t ht
    by_cases before : t≤d
    · rw [heldExact t before]
      exact ⟨(trace t before).2.2.2.2.2.1,(trace t before).2.2.2.2.2.2⟩
    · have eq : t=d+1 := by omega
      rw [eq,show R (d+1)=out from rfl,final]
      exact visits 1 le_rfl
  · dsimp [d,high] at *
    omega

end TwoTapes.Physical.Preparation
