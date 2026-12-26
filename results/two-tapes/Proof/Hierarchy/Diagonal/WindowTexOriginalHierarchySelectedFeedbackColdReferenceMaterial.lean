module
public import WindowTexOriginalHierarchyInternalizedStateLiftMaterial
public import WindowTexOriginalHierarchyOrdinaryInputTagAdapterMaterial
public import WindowTexOriginalHierarchyOrdinaryPaddedNumericLanguageMaterial
public import WindowTexActualWrappedFrameReturnMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- With both actual physical heads initially at the origin,
the ordinary input tags decode into the exact physical cold
configuration of the ordinary internalized online controller,
not an alternate initial witness or a preparatory scan. -/
theorem texHierarchySelectedFeedbackColdDecodeMaterial {q u v a b k g m : Nat}
    (V : TexHierarchyOrdinaryTableMaterial k (Fin m) (Fin g)) (answer : Fin m→Option Bool)
    (initial : TexHierarchyOrdinaryConfigurationMaterial k (Fin m) (Fin g))
    (fallback : TexTwoTapeOriginalWord a b)
    (inputA : Fin g→Fin a) (coldB : Fin b) (blank zero one : Fin g)
    (mode : Fin q) (virt : Fin v) (bits : List Bool):
    let c : Configuration q a b:=
      ⟨mode,fun z=>inputA (texHierarchyOrdinaryBinaryInputAtMaterial blank zero one bits z),fun _=>coldB,0,0⟩
    let start:=texActualNonrootPhysicalWrap (u:=u) c virt 0 0 0
      (none : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    let tagged : TexHierarchyOrdinaryConfigurationMaterial 2
        (TexHierarchyInternalizedControlMaterial (TexUnitSplitControl q u v k g) (Fin m) k g)
        (TexHierarchyOrdinaryTaggedInputAlphabetMaterial (TexTwoTapeOriginalWord a b)):=
      ⟨.working (.inl (mode,virt)) initial.state,fun _=>0,texHierarchyOrdinaryPhysicalInputTagsMaterial bits⟩
    texHierarchyOrdinaryInputTagConfigurationMaterial
      (texHierarchyTwoTapeInputTagDecodeMaterial inputA coldB blank zero one) tagged=
      texHierarchyInternalizedConfigurationMaterial V answer initial fallback start :=by
  intro c start tagged
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · funext i
    change 0=if i=0 then (0:Int) else 0
    simp
  · funext addr
    rcases addr with ⟨i,z⟩
    exact texHierarchyTwoTapeInputTagDecodeColdMaterial inputA coldB blank zero one bits i z

/-- Padded finite numeric ordinary reference input is exactly the
manuscript's original logical input on virtual tape zero, with
every other virtual tape blank and all virtual heads at zero.
The parked extra tape is an actual literal finite reference tape. -/
theorem texHierarchyPaddedNumericVirtualColdRecordMaterial (D : TexHierarchyOrdinaryDeciderMaterial) (bits : List Bool):
    texHierarchyOrdinaryVirtualRecordMaterial (texHierarchyOrdinaryPaddedNumericColdMaterial D bits)=
      (⟨fun j z=>if j.val=0 then texHierarchyOrdinaryBinaryInputAtMaterial
        (D.symbolCode.equiv D.blank) (D.symbolCode.equiv D.zero) (D.symbolCode.equiv D.one) bits z
        else D.symbolCode.equiv D.blank,fun _=>0⟩:TexActualVirtualRecordMaterial (D.p+1) D.symbolCode.width):=by
  change (⟨fun j z=>(texHierarchyOrdinaryPaddedNumericColdMaterial D bits).tape (j,z),fun _=>0⟩:
    TexActualVirtualRecordMaterial (D.p+1) D.symbolCode.width)=_
  apply congrArg (fun data : Fin (D.p+1)→Int→Fin D.symbolCode.width=>
    TexActualVirtualRecordMaterial.mk data (fun _=>0))
  funext j z
  change (if j.val=0∧0≤z then match bits[z.toNat]? with
      | none=>D.symbolCode.equiv D.blank
      | some b=>if b then D.symbolCode.equiv D.one else D.symbolCode.equiv D.zero
      else D.symbolCode.equiv D.blank)=if j.val=0 then texHierarchyOrdinaryBinaryInputAtMaterial
        (D.symbolCode.equiv D.blank) (D.symbolCode.equiv D.zero) (D.symbolCode.equiv D.one) bits z else D.symbolCode.equiv D.blank
  by_cases onA : j.val=0
  · by_cases positive : 0≤z
    · cases seen : bits[z.toNat]? with
      | none=>simp [onA,positive,texHierarchyOrdinaryBinaryInputAtMaterial,seen]
      | some bit=>cases bit <;> simp [onA,positive,texHierarchyOrdinaryBinaryInputAtMaterial,seen]
    · simp [onA,positive,texHierarchyOrdinaryBinaryInputAtMaterial]
  · simp [onA]

end TwoTapes.Physical.Preparation
