module
public import SharpSparseBases.AlgorithmMachineLocalGridJobs
public import SharpSparseBases.AlgorithmMachineLocalRankBijection
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
variable {d:ℕ} {b:Fin d→ℕ} {R N:ℕ}

def pointRadix (b:Fin d→ℕ) (N:ℕ):Fin (d+1)→ℕ:=Fin.lastCases N b

def pointEquiv (b:Fin d→ℕ) (N:ℕ):
    (∀i:Fin (d+1),Fin (pointRadix b N i))≃(GridIndex b×Fin N) where
  toFun x:=⟨fun i=>Fin.cast (by simp [pointRadix]) (x i.castSucc),
    Fin.cast (by simp [pointRadix]) (x (Fin.last d))⟩
  invFun p i:=Fin.lastCases
    (Fin.cast (by simp [pointRadix]) p.2)
    (fun j=>Fin.cast (by simp [pointRadix]) (p.1 j)) i
  left_inv x:=by funext i;refine Fin.lastCases ?_ (fun j=>?_) i <;> simp
  right_inv p:=by
    apply Prod.ext
    · funext i;simp
    · simp

def blockRadix (b:Fin d→ℕ) (R N P J:ℕ):Fin (P+J*(d+1))→ℕ:=
  Fin.addCases (fun _=>R) (fun k=>pointRadix b N (finProdFinEquiv.symm k).2)

def blockEquiv (b:Fin d→ℕ) (R N P J:ℕ):
    (∀i:Fin (P+J*(d+1)),Fin (blockRadix b R N P J i))≃
      ((Fin P→Fin R)×(Fin J→GridIndex b×Fin N)) where
  toFun x:=⟨fun i=>Fin.cast (by simp [blockRadix]) (x (Fin.castAdd _ i)),
    fun j=>pointEquiv b N fun i=>Fin.cast
      (by rw [blockRadix,Fin.addCases_right,Equiv.symm_apply_apply]) (x (Fin.natAdd P (finProdFinEquiv (j,i))))⟩
  invFun y i:=Fin.addCases
    (fun j=>Fin.cast (by simp [blockRadix]) (y.1 j))
    (fun k=>Fin.cast (by simp [blockRadix]) ((pointEquiv b N).symm
      (y.2 (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2)) i
  left_inv x:=by
    funext i
    refine Fin.addCases (fun j=>?_) (fun k=>?_) i
    · simp
    · apply Fin.ext
      simp only [Fin.addCases_right,Fin.val_cast]
      rw [Equiv.symm_apply_apply]
      simp only [Fin.val_cast]
      let f:Fin (J*(d+1))→ℕ:=fun l=>(x (Fin.natAdd P l)).val
      change f (finProdFinEquiv (finProdFinEquiv.symm k))=f k
      rw [Equiv.apply_symm_apply]
  right_inv y:=by
    apply Prod.ext
    · funext i;simp
    · funext j
      apply (pointEquiv b N).symm.injective
      rw [Equiv.symm_apply_apply]
      funext i;apply Fin.ext;dsimp only;rw [Fin.addCases_right]
      simp only [Fin.val_cast]
      let f:Fin J×Fin (d+1)→ℕ:=fun z=>((pointEquiv b N).symm (y.2 z.1) z.2).val
      change f (finProdFinEquiv.symm (finProdFinEquiv (j,i)))=f (j,i)
      rw [Equiv.symm_apply_apply]

theorem blockRadix_pos (R N P J:ℕ) (hR:0<R) (hN:0<N) (hb:∀i,0<b i)
    (i:Fin (P+J*(d+1))):0<blockRadix b R N P J i:=by
  refine Fin.addCases (fun j=>?_) (fun k=>?_) i
  · simpa [blockRadix] using hR
  · simp only [blockRadix,Fin.addCases_right]
    refine Fin.lastCases ?_ (fun j=>?_) (finProdFinEquiv.symm k).2
    · simpa [pointRadix] using hN
    · simpa [pointRadix] using hb j

theorem enumerates_blocks (R N P J:ℕ) (hR:0<R) (hN:0<N) (hb:∀i,0<b i)
    (z:(Fin P→Fin R)×(Fin J→GridIndex b×Fin N)):
    ∃! n:ℕ,n<LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N P J)) ∧
      ∀ j,((LocalOdometer.iterate (LocalOdometer.initialState (blockRadix b R N P J)) n).1 j).length=
        ((blockEquiv b R N P J).symm z j).val :=by
  exact LocalOdometer.exhaustive_digits _ (blockRadix_pos R N P J hR hN hb)
    ((blockEquiv b R N P J).symm z)

end SharpSparseBases.Algorithm.Binary.GridJobs
