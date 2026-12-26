module
public import WindowTexActualR6FirstResetDirectMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The 79-state local return fits by the genuine positive lane count in the already fixed direct
range6 (70+11*lanes). No runtime length changes the mode width. The
two local terminal indices are distinguished compile-time modes.
The distinct successor remains an explicit static factory argument
until the real next phase entry is authenticated. -/
def texActualR6Cue79ReturnEmbedIndexMaterial (W : TexActualR6CoreWidthsMaterial) (hLane : 0<W.lanes)
    (i : Fin 79) : Fin (texActualR6CoreRangeWidthMaterial W 6) :=
  ⟨i.val,by change i.val<70+11*W.lanes; have bound:=i.isLt; omega⟩

def texActualR6Cue79ReturnModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) (hLane : 0<W.lanes)
    (i : Fin 79) : Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 6 (texActualR6Cue79ReturnEmbedIndexMaterial W hLane i)

def texActualR6Cue79ReturnOutputMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) (hLane : 0<W.lanes)
    (zeroStop positiveStop : Fin 79) (next : Fin (q+texActualR6CoreExtraMaterial W))
    (i : Fin 79) : Fin (q+texActualR6CoreExtraMaterial W) :=
  if i=zeroStop ∨ i=positiveStop then next else texActualR6Cue79ReturnModeMaterial q W hLane i

def texActualR6Cue79ReturnDirectMaterial {q a b : Nat}
    (W : TexActualR6CoreWidthsMaterial) (hLane : 0<W.lanes) (localBank : Table 79 a b)
    (zeroStop positiveStop : Fin 79) (next : Fin (q+texActualR6CoreExtraMaterial W))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) a b) :
    Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) a b :=
  fun z x y=>
    if hit : texActualR6CoreOffsetMaterial W 6≤z.val ∧ z.val<texActualR6CoreOffsetMaterial W 6+79 then
      let i : Fin 79:=⟨z.val-texActualR6CoreOffsetMaterial W 6,by omega⟩
      let row:=localBank i x y
      ⟨texActualR6Cue79ReturnOutputMaterial q W hLane zeroStop positiveStop next row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else rest z x y

theorem texActualR6Cue79ReturnDirectExactRowMaterial {q a b : Nat}
    (W : TexActualR6CoreWidthsMaterial) (hLane : 0<W.lanes) (localBank : Table 79 a b)
    (zeroStop positiveStop : Fin 79) (next : Fin (q+texActualR6CoreExtraMaterial W))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin 79) (x : Fin a) (y : Fin b) :
    let z : Fin (texActualR6CoreExtraMaterial W):=
      ⟨texActualR6CoreOffsetMaterial W 6+i.val,by
        have room:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 6 23 (by decide)
        change texActualR6CoreOffsetMaterial W 6+(70+11*W.lanes)≤texActualR6CoreExtraMaterial W at room
        have bound:=i.isLt
        omega⟩
    let row:=localBank i x y
    texActualR6Cue79ReturnDirectMaterial W hLane localBank zeroStop positiveStop next rest z x y=
      ⟨texActualR6Cue79ReturnOutputMaterial q W hLane zeroStop positiveStop next row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  have zv : z.val=texActualR6CoreOffsetMaterial W 6+i.val := rfl
  have within : texActualR6CoreOffsetMaterial W 6≤z.val ∧ z.val<texActualR6CoreOffsetMaterial W 6+79 := by
    rw [zv]
    have bound:=i.isLt
    omega
  unfold texActualR6Cue79ReturnDirectMaterial
  rw [dite_eq_left within]
  have index (ok : z.val-texActualR6CoreOffsetMaterial W 6<79) :
      (⟨z.val-texActualR6CoreOffsetMaterial W 6,ok⟩ : Fin 79)=i := by
    apply Fin.ext
    change z.val-texActualR6CoreOffsetMaterial W 6=i.val
    omega
  rw [index]

/-- Existing code1 range5 reset remains untouched by this new
range6 overlay. Its own final paid row can produce literal local
entry0 directly; no extra transition is silently inserted. -/
theorem texActualR6Cue79ReturnOutsideMaterial {q a b : Nat}
    (W : TexActualR6CoreWidthsMaterial) (hLane : 0<W.lanes) (localBank : Table 79 a b)
    (zeroStop positiveStop : Fin 79) (next : Fin (q+texActualR6CoreExtraMaterial W))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (z : Fin (texActualR6CoreExtraMaterial W)) (x : Fin a) (y : Fin b)
    (outside : z.val<texActualR6CoreOffsetMaterial W 6 ∨ texActualR6CoreOffsetMaterial W 6+79≤z.val) :
    texActualR6Cue79ReturnDirectMaterial W hLane localBank zeroStop positiveStop next rest z x y=rest z x y := by
  have no : ¬(texActualR6CoreOffsetMaterial W 6≤z.val ∧ z.val<texActualR6CoreOffsetMaterial W 6+79) := by omega
  unfold texActualR6Cue79ReturnDirectMaterial
  rw [dite_eq_right no]

end TwoTapes.Physical.Preparation
