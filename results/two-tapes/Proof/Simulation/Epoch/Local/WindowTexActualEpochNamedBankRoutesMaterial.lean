module
public import WindowTexActualEpochGlobalCallerRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A named finite position in the existing exact eight physical
phase-bank list, not any new independently chosen table. A local
bank's actual terminal dispatch is to the named next entry. -/
def texActualEpochNamedBankMaterial {a b opening closing : Nat} (q : Nat)
    (T : TexActualEpochGlobalPhaseTablesMaterial a b opening closing) (i : Fin 8) :
    TexActualEpochStaticBankMaterial q (texActualEpochGlobalExtraMaterial opening closing) a b :=
  (texActualEpochGlobalBanksMaterial (q:=q) T)[i.val]'(by change i.val<8; exact i.isLt)

theorem texActualEpochNamedBankMemberMaterial {a b opening closing : Nat} (q : Nat)
    (T : TexActualEpochGlobalPhaseTablesMaterial a b opening closing) (i : Fin 8) :
    texActualEpochNamedBankMaterial q T i ∈ texActualEpochGlobalBanksMaterial T :=by
  unfold texActualEpochNamedBankMaterial
  exact List.getElem_mem (l:=texActualEpochGlobalBanksMaterial (q:=q) T) (n:=i.val) (by change i.val<8; exact i.isLt)

/-- The exact list has the eight actual local table widths. These
numeric positions and routes are dictated by the original native
fixed finite list, and the global selector is not inside a bank. -/
theorem texActualEpochNamedBankRoutesMaterial {a b opening closing : Nat} (q : Nat)
    (T : TexActualEpochGlobalPhaseTablesMaterial a b opening closing) :
    let bank:=texActualEpochNamedBankMaterial q T
    let entry:=fun i=>texActualEpochStaticBankModeMaterial (bank i) (bank i).entry
    (bank 0).size=12 ∧ (bank 1).size=12 ∧ (bank 2).size=opening ∧ (bank 3).size=closing ∧
    (bank 4).size=12 ∧ (bank 5).size=4 ∧ (bank 6).size=2 ∧ (bank 7).size=3 ∧
    (bank 0).next=entry 7 ∧ (bank 1).next=entry 4 ∧ (bank 2).next=entry 5 ∧
    (bank 3).next=entry 4 ∧ (bank 4).next=entry 2 ∧ (bank 5).next=entry 7 ∧
    (bank 6).next=entry 3 ∧ (bank 7).next=texActualEpochGlobalLaunchModeMaterial q opening closing :=by
  intro bank entry
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply Fin.ext
    change q+(24+opening+closing+12+4+2)=q+(24+opening+closing+12+4+2+0)
    omega
  · apply Fin.ext
    change q+(24+opening+closing)=q+(24+opening+closing+0)
    omega
  · apply Fin.ext
    change q+(24+opening+closing+12)=q+(24+opening+closing+12+0)
    omega
  · apply Fin.ext
    change q+(24+opening+closing)=q+(24+opening+closing+0)
    omega
  · rfl
  · apply Fin.ext
    change q+(24+opening+closing+12+4+2)=q+(24+opening+closing+12+4+2+0)
    omega
  · rfl
  · rfl

end TwoTapes.Physical.Preparation
