module
public import WindowTexActualRetainedPhysicalWritebackMaterial
public import WindowTexWindowTemplateAdvance
public import WindowTexOriginalActualStationaryEdgeAuthor
public import WindowTexCyclicMeasuredParkedBSeek
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualRetainedEdgeRewindTable {a b : Nat} (stop : Fin b → Bool) (reverse : Bool) : Table 2 a b :=
  fun q x y=>if q=0 then
    ⟨if stop y then 1 else 0,x,y,.stay,if stop y then .stay else texWindowTemplateBMotion (!reverse)⟩
  else ⟨q,x,y,.stay,.stay⟩

/-- After actual retained deposit, B is at the opposite end of
the record, not at the edge. Pay the real signed rewind back to
the temporary mark and one separate physical erase. This works
for either lane direction and does not infer an edge at the
writeback terminal. -/
theorem texOriginalActualRetainedEdgeConsumes {a b r k : Nat}
    (D : (Fin (k+1) → Bool)≃Fin r) (hr : 0<r) (reverse : Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (edge lo hi : Int) (m : Nat)
    (atFar : c.headB=texWindowTemplateBAddress reverse edge (6*m))
    (inside : ∀ i≤6*m,lo≤texWindowTemplateBAddress reverse edge i ∧ texWindowTemplateBAddress reverse edge i≤hi)
    (unique : ∀ z,lo≤z → z≤hi → texEpochLaneGuideRead D hr (c.tapeB z) (Fin.last k)=decide (z=edge))
    (ownsA ownsB writesB : Int → Prop) (park : ownsA c.headA)
    (lease : ∀ z,lo≤z → z≤hi → ownsB z) (grant : writesB edge) :
    let stop := fun w=>texEpochLaneGuideRead D hr w (Fin.last k)
    let seek := texOriginalActualRetainedEdgeRewindTable (a:=a) stop reverse
    let erase := texOriginalActualStationaryEdgeTable D hr false
    let T := phaseSpliceTable seek erase (1:Fin 2) (0:Fin 2)
    let n := 6*m+1
    let R := run T (phaseSpliceOldCfg 2 c)
    let y := R (n+1)
    (∀ t<n+1,(R t).state≠phaseSpliceNewMode 2 (1:Fin 2)) ∧ y.state=phaseSpliceNewMode 2 (1:Fin 2) ∧
    y.headA=c.headA ∧ y.headB=edge ∧ y.tapeA=c.tapeA ∧
    (∀ z,lo≤z → z≤hi → stop (y.tapeB z)=false) ∧
    (∀ z,z≠edge → y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,j≠Fin.last k → texEpochLaneGuideRead D hr (y.tapeB z) j=texEpochLaneGuideRead D hr (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hr (y.tapeB z)=texEpochRecordLeftRead hr (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hr) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hr) (c.tapeB z)) ∧
    (∀ t≤n+1,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro stop seek erase T n R y
  let dir := texWindowTemplateBMotion (!reverse)
  have loc (i : Nat) (hi : i≤6*m) :
      signedRulerAddress c.headB dir i=texWindowTemplateBAddress reverse edge (6*m-i) := by
    rw [atFar]
    have sub : Int.ofNat (6*m-i)=Int.ofNat (6*m)-Int.ofNat i := Int.ofNat_sub hi
    cases reverse
    · change edge+Int.ofNat (6*m)+(-1)*Int.ofNat i=edge+Int.ofNat (6*m-i)
      rw [sub,Int.neg_mul,Int.one_mul]
      omega
    · change edge-Int.ofNat (6*m)+1*Int.ofNat i=edge-Int.ofNat (6*m-i)
      rw [sub,Int.one_mul]
      omega
  have mark (i : Nat) (hi : i<n) : stop (c.tapeB (signedRulerAddress c.headB dir i))=decide (i+1=n) := by
    have bound : i≤6*m := by dsimp [n] at hi; omega
    rw [loc i bound]
    change texEpochLaneGuideRead D hr (c.tapeB (texWindowTemplateBAddress reverse edge (6*m-i))) (Fin.last k)=_
    rw [unique _ (inside _ (Nat.sub_le _ _)).1 (inside _ (Nat.sub_le _ _)).2]
    apply decide_eq_decide.mpr
    have atZero : texWindowTemplateBAddress reverse edge (6*m-i)=edge ↔ 6*m-i=0 := by
      cases reverse
      · change edge+Int.ofNat (6*m-i)=edge ↔ 6*m-i=0
        constructor
        · intro h
          have raw : edge+Int.ofNat (6*m-i)=edge+0 := h.trans (Int.add_zero edge).symm
          exact Int.ofNat_eq_zero.mp (Int.add_left_cancel raw)
        · intro h
          rw [h]
          change edge+0=edge
          exact Int.add_zero edge
      · change edge-Int.ofNat (6*m-i)=edge ↔ 6*m-i=0
        constructor
        · intro h
          have raw : Int.ofNat (6*m-i)=0 := by omega
          exact Int.ofNat_eq_zero.mp raw
        · intro h
          rw [h]
          change edge-0=edge
          exact Int.sub_zero edge
    exact atZero.trans (by dsimp [n]; omega)
  have own (i : Nat) (hi : i<n) : ownsB (signedRulerAddress c.headB dir i) := by
    rw [loc i (by dsimp [n] at hi; omega)]
    exact lease _ (inside _ (Nat.sub_le _ _)).1 (inside _ (Nat.sub_le _ _)).2
  have row (x : Fin a) (w : Fin (TexEpochRecordGuideSize r*b)) :
      seek 0 x w=⟨if stop w then 1 else 0,x,w,.stay,if stop w then .stay else dir⟩ := by
    rfl
  obtain ⟨early,hit,headB,echo⟩ := texMeasuredParkedBSeek seek (0:Fin 2) (1:Fin 2) stop dir row c n (Nat.succ_pos _) entry
    mark ownsA ownsB park own
  have endPose : (run seek c n).headB=edge := by
    rw [headB,loc (n-1) (by dsimp [n]; omega)]
    have eq : 6*m-(n-1)=0 := by dsimp [n]; omega
    rw [eq]
    cases reverse <;> simp [texWindowTemplateBAddress]
  let x := phaseSpliceView (0:Fin 2) (run seek c n)
  have xa : x.headA=c.headA := (echo n le_rfl).1
  have xb : x.headB=edge := endPose
  have xA : x.tapeA=c.tapeA := (echo n le_rfl).2.1
  have xB : x.tapeB=c.tapeB := (echo n le_rfl).2.2.1
  have ownEdge : ownsB x.headB := (echo n le_rfl).2.2.2.2
  obtain ⟨mode,ah,bh,held,cleared,outside,other,leftHeld,rawHeld,visits⟩ :=
    texOriginalActualStationaryEdgeOnePaid D hr false x rfl ownsA ownsB writesB
      (by rw [xa]; exact park) ownEdge (by rw [xb]; exact grant)
  obtain ⟨prefixPaid,post⟩ := runPhaseSpliceAtFirst seek erase (1:Fin 2) (0:Fin 2) c n hit
    (fun t ht=>by rw [early t ht]; decide)
  have prefExact (t : Nat) (hi:t≤n) : R t=phaseSpliceOldCfg 2 (run seek c t) := prefixPaid t hi
  have atEnd : y=phaseSpliceNewCfg 2 (run erase x 1) := post 0
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht eq
    rw [prefExact t (by omega)] at eq
    have v := congrArg Fin.val eq
    change (run seek c t).state.val=3 at v
    have lim := (run seek c t).state.isLt
    omega
  · rw [atEnd]; exact congrArg (phaseSpliceNewMode 2) mode
  · rw [atEnd]; exact ah.trans xa
  · rw [atEnd]; exact bh.trans xb
  · rw [atEnd]; exact held.trans xA
  · intro z hz hhi
    rw [atEnd]
    by_cases eq : z=edge
    · rw [eq,←xb]; exact cleared
    · have h := outside z (by rw [xb]; exact eq)
      change texEpochLaneGuideRead D hr ((run erase x 1).tapeB z) (Fin.last k)=false
      have h' : (run erase x 1).tapeB z=x.tapeB z := h
      rw [h',xB,unique z hz hhi,decide_eq_false eq]
  · intro z hz
    rw [atEnd]
    exact (outside z (by rw [xb]; exact hz)).trans (congrArg (fun tape=>tape z) xB)
  · intro z j hj
    rw [atEnd]; exact (other z j hj).trans (by rw [xB])
  · intro z
    rw [atEnd]; exact (leftHeld z).trans (by rw [xB])
  · intro z
    rw [atEnd]; exact (rawHeld z).trans (by rw [xB])
  · intro t ht
    by_cases before : t≤n
    · rw [prefExact t before]
      exact ⟨(echo t before).2.2.2.1,(echo t before).2.2.2.2⟩
    · have eq : t=n+1 := by omega
      rw [eq,show R (n+1)=y from rfl,atEnd]
      exact visits 1 le_rfl

end TwoTapes.Physical.Preparation
