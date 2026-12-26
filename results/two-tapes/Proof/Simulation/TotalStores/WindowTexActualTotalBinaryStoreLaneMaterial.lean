module
public import WindowTexActualVirtualRecordAndRoundMaterial
public import TrailingOriginalVirtualStorePostMoveReport
public import Mathlib.Data.Fintype.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

/-- Three physical glyphs: the actual blank is the permanent bottom
marker, and the other two glyphs encode the binary store values. -/
def texActualTotalStoreGlyphMaterial (blank:Fin 3)(bit:Bool):Fin 3 :=
  if blank=0 then (if bit then 2 else 1)
  else if blank=1 then (if bit then 2 else 0)
  else (if bit then 1 else 0)

theorem texActualTotalStoreGlyphNotBlankMaterial :
    ∀ blank:Fin 3,∀ bit:Bool,texActualTotalStoreGlyphMaterial blank bit≠blank := by
  decide

theorem texActualTotalStoreGlyphDecodeMaterial :
    ∀ blank:Fin 3,∀ bit:Bool,decide (texActualTotalStoreGlyphMaterial blank bit=texActualTotalStoreGlyphMaterial blank true)=bit := by
  decide

/-- The first request is computed only from the current command and
the current actual pre-move report. No history or future report. -/
def texActualTotalStoreFirstLaneActionMaterial
    (blank:Fin 3)(op:StoreOp)(scan:Fin 3):Fin 3×Motion :=
  match op with
  | .push _ => (scan,.right)
  | .pop => (blank,if scan=blank then .stay else .left)
  | .test => (scan,.stay)

/-- Second request uses the next actual pre-report, after the first
paid motion. Only a push writes the new top glyph. -/
def texActualTotalStoreSecondLaneActionMaterial
    (blank:Fin 3)(op:StoreOp)(scan:Fin 3):Fin 3×Motion :=
  match op with
  | .push bit => (texActualTotalStoreGlyphMaterial blank bit,.stay)
  | .pop => (scan,.stay)
  | .test => (scan,.stay)

/-- Reply is earned from the original pre-report, including the
literal false fallback for empty pop and test. -/
def texActualTotalStoreLaneReplyMaterial
    (blank:Fin 3)(op:StoreOp)(scan:Fin 3):Bool :=
  match op with
  | .push bit => bit
  | .pop => decide (scan=texActualTotalStoreGlyphMaterial blank true)
  | .test => decide (scan≠blank)

structure TexActualTotalStoreLaneMaterial where
  data:Int→Fin 3
  head:Int

/-- Literal projection of the existing virtual round: write at old
head, move by its signed unit offset. -/
def texActualTotalStoreLaneRoundMaterial
    (v:TexActualTotalStoreLaneMaterial)(cmd:Fin 3×Motion):TexActualTotalStoreLaneMaterial :=
  ⟨fun z=>if z=v.head then cmd.1 else v.data z,v.head+cmd.2.offset⟩

def TexActualTotalStoreLaneFrameMaterial (blank:Fin 3)
    (v:TexActualTotalStoreLaneMaterial)(stack:List Bool):Prop :=
  v.head=Int.ofNat stack.length ∧ v.data 0=blank ∧
    ∀ (j:Nat)(bit:Bool),stack[j]?=some bit → v.data (v.head-(j:Int))=texActualTotalStoreGlyphMaterial blank bit

theorem texActualTotalStoreLaneEchoDataMaterial (v:TexActualTotalStoreLaneMaterial)(move:Motion):
    (texActualTotalStoreLaneRoundMaterial v (v.data v.head,move)).data=v.data := by
  funext z
  change (if z=v.head then v.data v.head else v.data z)=v.data z
  by_cases h:z=v.head
  · rw [h,ite_eq_left rfl]
  · exact ite_eq_right h

theorem texActualTotalStoreLaneEchoStayMaterial (v:TexActualTotalStoreLaneMaterial):
    texActualTotalStoreLaneRoundMaterial v (v.data v.head,.stay)=v := by
  cases v with
  | mk tape head =>
    have h:(fun z=>if z=head then tape head else tape z)=tape:=
      texActualTotalStoreLaneEchoDataMaterial ⟨tape,head⟩ .stay
    change (⟨(fun z=>if z=head then tape head else tape z),head+0⟩:TexActualTotalStoreLaneMaterial)=⟨tape,head⟩
    rw [h,Int.add_zero]

theorem texActualTotalStoreLaneBlankFrameMaterial (blank:Fin 3):
    TexActualTotalStoreLaneFrameMaterial blank ⟨fun _=>blank,0⟩ [] := by
  refine ⟨rfl,rfl,?_⟩
  intro j bit hit
  have bad:(none:Option Bool)=some bit:=List.getElem?_nil.symm.trans hit
  cases bad

end TwoTapes.Physical.Preparation
