module
public import WindowTexActualRootStationaryLoadRunMaterial
public import WindowTexActualRootSelectedLanePutMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact physical tape model of each measured selected lane prefix.
The source is the actual A word read by the fixed finite decoder.
Every different lane and protected field is retained by the
native selected shared-record setter. -/
theorem texActualRootSelectedLanePrefixFieldsMaterial {a p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool))
    (lane : Fin k) (consume : Bool) (readA : Fin a→Fin g×Bool)
    (c : Configuration 3 a (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) (n : Nat) :
    let gr:=texEpochRecordGuidePos hg
    let read:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    let put:=fun w x=>texActualRootSelectedLanePutMaterial hp hd hh hr hg D E lane consume w (readA x)
    let B:=texActualRootStationaryLoadedPrefixMaterial c put n
    (∀ z,texEpochRecordLeftRead hg (B z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (B z)).2=
        (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (c.tapeB z)).2 ∧
      (∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead D hg (B z) j=texEpochLaneGuideRead D hg (c.tapeB z) j)) ∧
    (∀ i<n,let z:=c.headB+Int.ofNat i;
      (∀ j,read (B z) j=if j=lane then readA (c.tapeA (c.headA+Int.ofNat i)) else read (c.tapeB z) j) ∧
      texEpochLaneGuideRead D hg (B z) (Fin.last k)=
        (if consume then false else texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k))) ∧
    (∀ z,z<c.headB ∨ c.headB+Int.ofNat n≤z → B z=c.tapeB z) := by
  intro gr read put B
  have atInside (z : Int) (hz : c.headB≤z ∧ z<c.headB+Int.ofNat n) :
      B z=put (c.tapeB z) (c.tapeA (c.headA+(z-c.headB))) :=ite_eq_left hz
  have atOutside (z : Int) (hz : ¬(c.headB≤z ∧ z<c.headB+Int.ofNat n)) :
      B z=c.tapeB z :=ite_eq_right hz
  refine ⟨?_,?_,?_⟩
  · intro z
    by_cases inside : c.headB≤z ∧ z<c.headB+Int.ofNat n
    · rw [atInside z inside]
      have f:=texActualRootSelectedLanePutFieldsMaterial hp hd hh hr hg D E lane consume (c.tapeB z)
        (readA (c.tapeA (c.headA+(z-c.headB))))
      exact ⟨f.2.1,f.2.2.2.2,f.2.2.2.1⟩
    · rw [atOutside z inside]
      exact ⟨rfl,rfl,fun _ _=>rfl⟩
  · intro i hi
    let z:=c.headB+Int.ofNat i
    have nn : 0≤Int.ofNat i:=Int.natCast_nonneg i
    have cast : Int.ofNat i<Int.ofNat n:=Int.ofNat_lt.mpr hi
    have inside : c.headB≤z ∧ z<c.headB+Int.ofNat n :=by
      dsimp only [z]
      constructor <;> omega
    have src : c.headA+(z-c.headB)=c.headA+Int.ofNat i :=by
      dsimp only [z]
      omega
    change (∀ j,read (B z) j=if j=lane then readA (c.tapeA (c.headA+Int.ofNat i)) else read (c.tapeB z) j) ∧ _
    rw [atInside z inside,src]
    have f:=texActualRootSelectedLanePutFieldsMaterial hp hd hh hr hg D E lane consume (c.tapeB z)
      (readA (c.tapeA (c.headA+Int.ofNat i)))
    exact ⟨f.1,f.2.2.1⟩
  · intro z off
    apply atOutside
    omega

end TwoTapes.Physical.Preparation
