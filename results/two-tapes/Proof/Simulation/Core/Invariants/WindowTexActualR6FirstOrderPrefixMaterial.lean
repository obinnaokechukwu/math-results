module
public import WindowTexActualR6Cue79ReturnDirectMaterial
public import WindowTexActualFirstChildTemplateLensMaterial
public import WindowTexActualFirstChildOrderTemplateRowsMaterial
public import WindowTexActualFirstReturnBRecordReadsMaterial
public import WindowTexActualEpochLaneGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal actual first comparator of the first lane in the
original all-lane bank. The authentic first lane starts at its
local index 0. The selected carrier and fresh m-cap are exactly
the existing physical A and B fields. -/
def texActualSelectedFirstOrderTableMaterial {a b p h k g : Nat}
    (hk : 0<k) (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) :
    Table 13 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) :=
  let lane : Fin k:=⟨0,hk⟩
  let enter:=fun w=>texEpochLaneGuideRead G hg w lane.castSucc
  let returned:=fun w=>(E (texActualFirstReturnBDataMaterial hp hd hh hr (texEpochRecordGuidePos hg) w) lane).2
  texActualFirstChildOrderTemplateTableMaterial (texActualFirstChildTemplateLensMaterial hp ha hA E lane) enter returned

/-- Original exact all-lane width k*(315+2*k)+10 has the first
13 real comparator controls, from genuine k>0. This is a
numeric width proof, not an assertion that all suffix rows have
already been implemented. -/
theorem texActualFirstOrderAllLaneRoomMaterial (k : Nat) (hk : 0<k) :
    13≤k*(315+2*k)+10 := by
  have bound : 1*(315+2*k)≤k*(315+2*k) := Nat.mul_le_mul_right _ hk
  rw [Nat.one_mul] at bound
  omega

def texActualR6FirstOrderEmbedIndexMaterial (W : TexActualR6CoreWidthsMaterial)
    (hWidth : 13≤W.epochAllLaneModes) (i : Fin 13) : Fin (texActualR6CoreRangeWidthMaterial W 8) :=
  ⟨i.val,by change i.val<W.epochAllLaneModes; exact i.isLt.trans_le hWidth⟩

def texActualR6FirstOrderModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    (hWidth : 13≤W.epochAllLaneModes) (i : Fin 13) : Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 8 (texActualR6FirstOrderEmbedIndexMaterial W hWidth i)

def texActualR6FirstOrderEntryMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    (hWidth : 13≤W.epochAllLaneModes) : Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6FirstOrderModeMaterial q W hWidth 0

/-- Actual new returned cue79 ends by entering the first
comparator's genuine range8 mode0. Core mode separation is
numeric on the fixed original ranges, not inferred as a
postcondition of some unrelated run. -/
theorem texActualR6Cue79FirstOrderEntryApartMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    (hLane : 0<W.lanes) (hWidth : 13≤W.epochAllLaneModes) :
    ∀ i,texActualR6Cue79ReturnModeMaterial q W hLane i≠texActualR6FirstOrderEntryMaterial q W hWidth := by
  intro i
  exact texActualR6CoreModesDisjointMaterial q W 6 8 (by decide)
    (texActualR6Cue79ReturnEmbedIndexMaterial W hLane i)
    (texActualR6FirstOrderEmbedIndexMaterial W hWidth 0)

/-- Install precisely the comparator's actual proper-prefix rows
at the original first lane's initial range8 addresses. Its three
terminal output modes are left to the real sign-specific suffix
of the full chosen bank: those rows are deliberately delegated
to rest, never synthesized from the comparator. This fixes the
real initial range8 successor now, without claiming the suffix
or whole-lane run. -/
def texActualR6FirstOrderPrefixSuffixMaterial {q a b : Nat}
    (W : TexActualR6CoreWidthsMaterial) (hWidth : 13≤W.epochAllLaneModes)
    (L : Table 13 a b)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b) :
    Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b :=
  fun z x y=>
    if hit : texActualR6CoreOffsetMaterial W 8≤z.val ∧ z.val<texActualR6CoreOffsetMaterial W 8+13 then
      let i : Fin 13:=⟨z.val-texActualR6CoreOffsetMaterial W 8,by omega⟩
      if i=8 ∨ i=10 ∨ i=12 then rest z x y else
        let row:=L i x y
        ⟨texActualR6FirstOrderModeMaterial q W hWidth row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else rest z x y

theorem texActualR6FirstOrderPrefixSuffixExactRowMaterial {q a b : Nat}
    (W : TexActualR6CoreWidthsMaterial) (hWidth : 13≤W.epochAllLaneModes)
    (L : Table 13 a b)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin 13) (h8 : i≠8) (h10 : i≠10) (h12 : i≠12) (x : Fin a) (y : Fin b) :
    let z : Fin (texActualR6CoreExtraMaterial W):=
      ⟨texActualR6CoreOffsetMaterial W 8+i.val,by
        have room:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 8 23 (by decide)
        change texActualR6CoreOffsetMaterial W 8+W.epochAllLaneModes≤texActualR6CoreExtraMaterial W at room
        have cap:=i.isLt
        omega⟩
    let row:=L i x y
    texActualR6FirstOrderPrefixSuffixMaterial W hWidth L rest z x y=
      ⟨texActualR6FirstOrderModeMaterial q W hWidth row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  have zv : z.val=texActualR6CoreOffsetMaterial W 8+i.val := rfl
  have inside : texActualR6CoreOffsetMaterial W 8≤z.val ∧ z.val<texActualR6CoreOffsetMaterial W 8+13 := by
    rw [zv]
    have cap:=i.isLt
    omega
  unfold texActualR6FirstOrderPrefixSuffixMaterial
  rw [dite_eq_left inside]
  have index (ok : z.val-texActualR6CoreOffsetMaterial W 8<13) :
      (⟨z.val-texActualR6CoreOffsetMaterial W 8,ok⟩ : Fin 13)=i := by
    apply Fin.ext
    change z.val-texActualR6CoreOffsetMaterial W 8=i.val
    omega
  rw [index,ite_eq_right (fun h=>h.elim h8 (fun h=>h.elim h10 h12))]

end TwoTapes.Physical.Preparation
