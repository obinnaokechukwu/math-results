module
public import WindowTexActualSelectedFrameI1RawColumnsMaterial
public import WindowTexActualSharedUnitRawSetterMaterial
public import WindowTexActualVirtualExitRelationMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual close writer reads the literal same packed B
logical tuple as the original selected I1 and I4 decoder.
The chosen U and V are unchanged. -/
theorem texActualRootReturnedUVRawColumnMaterial {a b r p pa pb h k g : Nat}
    (hA : 0<ConsumedPackedA a) (hrA : 0<r) (hb : 0<b) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (raw : UnaryCountCodec (ConsumedPackedA a) b pa pb) (E : Fin p≃(Fin k→Fin g×Bool))
    (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) (j : Fin k) :
    let base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E w j=
      (V.symbol (U.keepB w) j,V.marked (U.keepB w) j) :=by
  intro base U V
  have fields:=texActualSelectedFullReaderColumnMaterial hA hrA hb hp hd hr hg raw E w j
  exact Prod.ext fields.1.symm fields.2.1.symm

/-- Native I4 return chart on exact selected U/V yields the raw
physical B columns consumed by the actual positiveClose
writer, in the same original entry-centered coordinates. -/
theorem texActualRootReturnedUVCloseColumnsMaterial {a b r p pa pb h k g : Nat}
    (hA : 0<ConsumedPackedA a) (hrA : 0<r) (hb : 0<b) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (raw : UnaryCountCodec (ConsumedPackedA a) b pa pb) (E : Fin p≃(Fin k→Fin g×Bool))
    (N : Nat) (D0 : Int) (tape : Int→Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (input output : TexActualVirtualRecordMaterial k g)
    (chart :
      let base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
      let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
      let V:=texNestedChildRecordView hp
        (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
      TexActualVirtualStationaryColumns N (fun w j=>V.symbol (U.keepB w) j)
        (fun w j=>V.marked (U.keepB w) j) (fun i=>tape (D0+Int.ofNat i.val)) input output) :
    ∀ i≤4*N,∀ j,texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E (tape (D0+Int.ofNat i)) j=
      (output.data j (input.head j-2*Int.ofNat N+Int.ofNat i),
        decide (input.head j-2*Int.ofNat N+Int.ofNat i=output.head j)) :=by
  intro i hi j
  let col : Fin (4*N+1):=⟨i,by omega⟩
  have coord : texActualFixedRecordCoordinate input N col.val j=input.head j-2*Int.ofNat N+Int.ofNat i:=by
    unfold texActualFixedRecordCoordinate
    change input.head j+Int.ofNat i-Int.ofNat (2*N)=_
    rw [show Int.ofNat (2*N)=2*Int.ofNat N from Int.natCast_mul _ _]
    omega
  have returned:=chart col j
  rw [coord] at returned
  exact (texActualRootReturnedUVRawColumnMaterial hA hrA hb hp hd hh hr hg raw E (tape (D0+Int.ofNat i)) j).trans
    (Prod.ext returned.1 returned.2)

end TwoTapes.Physical.Preparation
