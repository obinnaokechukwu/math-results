module
public import WindowTexActualTotalBinaryStoreParallelRoundsMaterial
public import TrailingOriginalPaperPhysicalPrePort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

/-- A finite feedback port on the same physical work tapes. The current
command and its earned reply are fixed finite latches; the raw
simulator control is kept unchanged. -/
inductive TexActualTotalStorePortPhaseMaterial (Q:Type)(k:Nat) where
  | boot (q:Q)
  | inputReady (q:Q)(scan:Fin k→Fin 3)
  | firstWork (q:Q)(held:StoreTuple k)(answer:Fin k→Bool)
  | secondReady (q:Q)(held:StoreTuple k)(answer:Fin k→Bool)(scan:Fin k→Fin 3)
  | secondWork (q:Q)(answer:Fin k→Bool)

def texActualTotalStorePortUnderlyingMaterial {Q:Type}{k:Nat}:
    TexActualTotalStorePortPhaseMaterial Q k→OriginalPaperPreDriverPhase Q
  | .boot q=>.working q
  | .inputReady q _=>.inputReady q
  | .firstWork q _ _=>.working q
  | .secondReady q _ _ _=>.inputReady q
  | .secondWork q _=>.working q

/-- Literal lifted working rows. Intermediate simulator reports are
never returned as store answers. The final report retains its earned
scan for the next command; only then may the input move right. -/
def texActualTotalStoreBootLiftMaterial {p k:Nat}{Q Sym:Type}
    (raw:Action p Q Sym (Fin k→Fin 3)):TrailingAction p (TexActualTotalStorePortPhaseMaterial Q k) Sym (Fin k→Bool) :=
  match raw.reply with
  | none=>⟨⟨.boot raw.control,raw.write,raw.move,none⟩,false⟩
  | some scan=>⟨⟨.inputReady raw.control scan,raw.write,raw.move,none⟩,false⟩

def texActualTotalStoreFirstWorkLiftMaterial {p k:Nat}{Q Sym:Type}
    (held:StoreTuple k)(answer:Fin k→Bool)(raw:Action p Q Sym (Fin k→Fin 3)):
    TrailingAction p (TexActualTotalStorePortPhaseMaterial Q k) Sym (Fin k→Bool) :=
  match raw.reply with
  | none=>⟨⟨.firstWork raw.control held answer,raw.write,raw.move,none⟩,false⟩
  | some scan=>⟨⟨.secondReady raw.control held answer scan,raw.write,raw.move,none⟩,false⟩

def texActualTotalStoreSecondWorkLiftMaterial {p k:Nat}{Q Sym:Type}
    (answer:Fin k→Bool)(raw:Action p Q Sym (Fin k→Fin 3)):
    TrailingAction p (TexActualTotalStorePortPhaseMaterial Q k) Sym (Fin k→Bool) :=
  match raw.reply with
  | none=>⟨⟨.secondWork raw.control answer,raw.write,raw.move,none⟩,false⟩
  | some scan=>⟨⟨.inputReady raw.control scan,raw.write,raw.move,some answer⟩,true⟩

/-- Actual staged driver: one consult on the current input command,
and one stationary internal accept with no source consult for the
second subround. Each accept is exactly the same paid stationary work
tick as the reference pre-driver. -/
def texActualTotalStorePhysicalPortMaterial {p k:Nat}{Q Sym:Type}
    (program:OriginalPaperPreWorkProgram p k Q Sym (Fin 3))(blank:Fin 3):
    TrailingMachine p (TexActualTotalStorePortPhaseMaterial Q k) (StoreTuple k) Sym (Fin k→Bool) where
  firstRequest:=fun state _ xs=>match state with
    | .boot q=>originalPaperPortCoinRequest (program.asks q xs)
    | .inputReady _ _=>.consult
    | .firstWork q _ _=>originalPaperPortCoinRequest (program.asks q xs)
    | .secondReady _ _ _ _=>.neither
    | .secondWork q _=>originalPaperPortCoinRequest (program.asks q xs)
  coinAfterConsult:=fun _ _ _ _=>false
  consultAfterCoin:=fun _ _ _ _=>false
  transition:=fun state _ fresh xs bit=>match state with
    | .boot q=>texActualTotalStoreBootLiftMaterial (program.workTick q xs bit)
    | .inputReady q scan=>match fresh with
      | none=>⟨⟨.inputReady q scan,xs,fun _=>.stay,none⟩,false⟩
      | some cmd=>⟨⟨.firstWork (program.accept q (texActualTotalStoreFirstActionMaterial blank cmd scan)) cmd
          (texActualTotalStoreReplyMaterial blank cmd scan),xs,fun _=>.stay,none⟩,false⟩
    | .firstWork q held answer=>texActualTotalStoreFirstWorkLiftMaterial held answer (program.workTick q xs bit)
    | .secondReady q held answer scan=>⟨⟨.secondWork (program.accept q (texActualTotalStoreSecondActionMaterial blank held scan)) answer,xs,fun _=>.stay,none⟩,false⟩
    | .secondWork q answer=>texActualTotalStoreSecondWorkLiftMaterial answer (program.workTick q xs bit)

private def texActualTotalStoreOpCodeMaterial : StoreOp→Bool⊕(Unit⊕Unit)
  | .push b=>.inl b
  | .pop=>.inr (.inl ())
  | .test=>.inr (.inr ())

theorem texActualTotalStoreOpFiniteMaterial : Finite StoreOp := by
  apply Finite.of_injective texActualTotalStoreOpCodeMaterial
  intro a b eq
  cases a <;> cases b <;> simp_all [texActualTotalStoreOpCodeMaterial]

private def texActualTotalStorePortCodeMaterial {Q:Type}{k:Nat}:
    TexActualTotalStorePortPhaseMaterial Q k→
      Q⊕((Q×(Fin k→Fin 3))⊕((Q×StoreTuple k×(Fin k→Bool))⊕
      ((Q×StoreTuple k×(Fin k→Bool)×(Fin k→Fin 3))⊕(Q×(Fin k→Bool)))))
  | .boot q=>.inl q
  | .inputReady q scan=>.inr (.inl (q,scan))
  | .firstWork q held answer=>.inr (.inr (.inl (q,held,answer)))
  | .secondReady q held answer scan=>.inr (.inr (.inr (.inl (q,held,answer,scan))))
  | .secondWork q answer=>.inr (.inr (.inr (.inr (q,answer))))

/-- The port has genuinely finite control; neither the logical store
nor the history of input commands is stored in it. -/
theorem texActualTotalStorePhysicalPortFiniteMaterial {Q:Type}[Finite Q](k:Nat):
    Finite (TexActualTotalStorePortPhaseMaterial Q k) := by
  let _ : Finite StoreOp := texActualTotalStoreOpFiniteMaterial
  let _ : Fintype StoreOp := Fintype.ofFinite StoreOp
  let _ : Fintype Q := Fintype.ofFinite Q
  apply Finite.of_injective (@texActualTotalStorePortCodeMaterial Q k)
  intro a b eq
  cases a <;> cases b <;> simp_all [texActualTotalStorePortCodeMaterial]

end TwoTapes.Physical.Preparation
