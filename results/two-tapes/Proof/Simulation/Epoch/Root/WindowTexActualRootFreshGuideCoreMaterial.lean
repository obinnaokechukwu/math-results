module
public import WindowTexActualEpochLaneGuideLens
public import WindowUnaryRulerPackedCodec
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual finite guide writer and two protected observations. The
concrete selected carrier later supplies these fields from its native
record-left/lane-guide setters. No actual clock or endpoint is assumed. -/
structure TexActualRootFreshGuideCodecMaterial (b rawCount dataCount : Nat) where
  tag : Fin b → Fin 4
  put : Fin b → Fin 4 → Fin b
  rawData : Fin b → Fin rawCount
  recordTuple : Fin b → Fin dataCount
  tagPut : ∀ w t,tag (put w t)=t
  rawPut : ∀ w t,rawData (put w t)=rawData w
  tuplePut : ∀ w t,recordTuple (put w t)=recordTuple w

variable {b rawCount dataCount : Nat} (G : TexActualRootFreshGuideCodecMaterial b rawCount dataCount)
def texActualRootFreshGuideRawDataMaterial (w : Fin b) : Fin rawCount := G.rawData w
def texActualRootFreshGuideRawTagMaterial (w : Fin b) : Fin 4 := G.tag w
def texActualRootFreshGuideRawHighMaterial (w : Fin b) : Bool := decide (texActualRootFreshGuideRawTagMaterial G (id w)=2)
def texActualRootFreshGuideLowMaterial (w : Fin b) : Bool := decide (texActualRootFreshGuideRawTagMaterial G (id w)=1)
def texActualRootFreshGuideStoreMaterial (w : Fin b) (t : Fin 4) : Fin b := G.put w t
def texActualRootFreshGuideRecordTupleMaterial (w : Fin b) : Fin dataCount := G.recordTuple w

def texActualRootFreshGuidePaintRowMaterial {u : Nat} (lowA highA : Fin u → Bool)
    (first : Bool) (q next : Fin 10) (x : Fin u) (y : Fin b) :
    Instruction 10 u b :=
  if highA x then
    ⟨next, x, texActualRootFreshGuideStoreMaterial G y (if first && lowA x then 1 else 0), .stay, .right⟩
  else
    ⟨q, x, texActualRootFreshGuideStoreMaterial G y (if first && lowA x then 1 else 0), .right, .right⟩

def texActualRootFreshGuideBackARowMaterial {u d : Nat} (lowA : Fin u → Bool)
    (q next : Fin 10) (x : Fin u) (y : Fin d) : Instruction 10 u d :=
  if lowA x then ⟨next, x, y, .stay, .stay⟩
  else ⟨q, x, y, .left, .stay⟩

/-- These ten finite states, and not N or the physical addresses, drive
the complete four-pass guide author and its rewind. -/
def texActualRootFreshGuideAuthorTableMaterial {u : Nat} (lowA highA : Fin u → Bool) :
    Table 10 u b := fun q x y =>
  if q = 0 then texActualRootFreshGuidePaintRowMaterial G lowA highA true 0 1 x y
  else if q = 1 then texActualRootFreshGuideBackARowMaterial lowA 1 2 x y
  else if q = 2 then texActualRootFreshGuidePaintRowMaterial G lowA highA false 2 3 x y
  else if q = 3 then texActualRootFreshGuideBackARowMaterial lowA 3 4 x y
  else if q = 4 then texActualRootFreshGuidePaintRowMaterial G lowA highA false 4 5 x y
  else if q = 5 then texActualRootFreshGuideBackARowMaterial lowA 5 6 x y
  else if q = 6 then texActualRootFreshGuidePaintRowMaterial G lowA highA false 6 7 x y
  else if q = 7 then ⟨8, x, texActualRootFreshGuideStoreMaterial G y 2, .stay, .stay⟩
  else if q = 8 then
    let leftA := lowA x
    let leftB := texActualRootFreshGuideLowMaterial G y
    ⟨if leftA && leftB then 9 else 8, x, y,
      if leftA then .stay else .left, if leftB then .stay else .left⟩
  else ⟨q, x, y, .stay, .stay⟩

def texActualRootFreshGuidePaintModeMaterial (p : Fin 4) : Fin 10 :=
  ⟨2*p.val, by have h := p.isLt; omega⟩

def texActualRootFreshGuideBackAModeMaterial (p : Fin 3) : Fin 10 :=
  ⟨2*p.val+1, by have h := p.isLt; omega⟩

/-- Exact B tape during the four passes, before the literal high stamp.
Every painted interior cell is cleared, even with arbitrary old guides. -/
def texActualRootFreshGuideClearedPrefixMaterial
    (tape : Int → Fin b) (P : Int) (d : Nat) :
    Int → Fin b := fun z =>
  if P ≤ z ∧ z < P+Int.ofNat d then
    texActualRootFreshGuideStoreMaterial G (tape z) (if z = P then 1 else 0)
  else tape z

def texActualRootFreshGuideCompletedTapeMaterial
    (tape : Int → Fin b) (P : Int) (N : Nat) :
    Int → Fin b :=
  overwrite (texActualRootFreshGuideClearedPrefixMaterial G tape P (4*N))
    (P+Int.ofNat (4*N)) (texActualRootFreshGuideStoreMaterial G (tape (P+Int.ofNat (4*N))) 2)

theorem texActualRootFreshGuideStoreFieldsMaterial (w : Fin b) (t : Fin 4) :
    let out:=texActualRootFreshGuideStoreMaterial G w t
    texActualRootFreshGuideRawDataMaterial G out=texActualRootFreshGuideRawDataMaterial G w ∧
    texActualRootFreshGuideRawTagMaterial G out=t ∧
    texActualRootFreshGuideRecordTupleMaterial G out=texActualRootFreshGuideRecordTupleMaterial G w :=
  ⟨G.rawPut w t,G.tagPut w t,G.tuplePut w t⟩

end TwoTapes.Physical.Preparation
