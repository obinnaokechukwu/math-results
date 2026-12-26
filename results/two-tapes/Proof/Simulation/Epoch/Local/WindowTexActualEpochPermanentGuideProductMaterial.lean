module
public import WindowTexActualRootSelectedDeepAReplaceMaterial
public import WindowTexActualEpochFixedUnitBankMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Fixed deepest physical alphabet: one logical permanent tuple
and one independent finite epoch-guide tuple. No recursive frame
uses new alphabet symbols. Alignment flags survive because the
recursive machine protects this entire deepest original word. -/
abbrev TexActualEpochBaseAMaterial (perm guides : Nat) := perm*guides

def texActualEpochPermanentGuidePackMaterial {perm guides k g : Nat}
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (data : Fin k→Fin g×Bool) (flags : Fin k→Bool) : Fin (TexActualEpochBaseAMaterial perm guides) :=
  finProdFinEquiv (EP.symm data,EG.symm flags)

def texActualEpochPermanentReadMaterial {perm guides k g : Nat}
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (w : Fin (TexActualEpochBaseAMaterial perm guides)) :=
  EP ((finProdFinEquiv.symm w : Fin perm×Fin guides).1)

def texActualEpochGuideReadMaterial {perm guides k : Nat}
    (EG : Fin guides≃(Fin k→Bool)) (w : Fin (TexActualEpochBaseAMaterial perm guides)) :=
  EG ((finProdFinEquiv.symm w : Fin perm×Fin guides).2)

def texActualEpochPermanentPutMaterial {perm guides k g : Nat}
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (w : Fin (TexActualEpochBaseAMaterial perm guides))
    (data : Fin k→Fin g×Bool) : Fin (TexActualEpochBaseAMaterial perm guides) :=
  finProdFinEquiv (EP.symm data,(finProdFinEquiv.symm w : Fin perm×Fin guides).2)

def texActualEpochGuidePutMaterial {perm guides k : Nat}
    (EG : Fin guides≃(Fin k→Bool)) (w : Fin (TexActualEpochBaseAMaterial perm guides))
    (flags : Fin k→Bool) : Fin (TexActualEpochBaseAMaterial perm guides) :=
  finProdFinEquiv ((finProdFinEquiv.symm w : Fin perm×Fin guides).1,EG.symm flags)

theorem texActualEpochPermanentGuidePackFieldsMaterial {perm guides k g : Nat}
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (data : Fin k→Fin g×Bool) (flags : Fin k→Bool) :
    let w:=texActualEpochPermanentGuidePackMaterial EP EG data flags
    texActualEpochPermanentReadMaterial EP w=data ∧ texActualEpochGuideReadMaterial EG w=flags := by
  intro w
  unfold w texActualEpochPermanentGuidePackMaterial texActualEpochPermanentReadMaterial texActualEpochGuideReadMaterial
  rw [Equiv.symm_apply_apply]
  exact ⟨EP.apply_symm_apply data,EG.apply_symm_apply flags⟩

theorem texActualEpochPermanentPutFieldsMaterial {perm guides k g : Nat}
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (w : Fin (TexActualEpochBaseAMaterial perm guides)) (data : Fin k→Fin g×Bool) :
    let y:=texActualEpochPermanentPutMaterial EP w data
    texActualEpochPermanentReadMaterial EP y=data ∧
    texActualEpochGuideReadMaterial EG y=texActualEpochGuideReadMaterial EG w := by
  intro y
  unfold y texActualEpochPermanentPutMaterial texActualEpochPermanentReadMaterial texActualEpochGuideReadMaterial
  rw [Equiv.symm_apply_apply]
  exact ⟨EP.apply_symm_apply data,rfl⟩

theorem texActualEpochGuidePutFieldsMaterial {perm guides k g : Nat}
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (w : Fin (TexActualEpochBaseAMaterial perm guides)) (flags : Fin k→Bool) :
    let y:=texActualEpochGuidePutMaterial EG w flags
    texActualEpochPermanentReadMaterial EP y=texActualEpochPermanentReadMaterial EP w ∧
    texActualEpochGuideReadMaterial EG y=flags := by
  intro y
  unfold y texActualEpochGuidePutMaterial texActualEpochPermanentReadMaterial texActualEpochGuideReadMaterial
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl,EG.apply_symm_apply flags⟩

end TwoTapes.Physical.Preparation
