module
public import SharpSparseBases.AlgorithmMachineGridJobIndex
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
variable {d:ℕ} {b:Fin d→ℕ} {R N:ℕ}

def rankedBlockRadix {K:ℕ} (rank:Fin K→ℕ) (R P J:ℕ):Fin (P+J*K)→ℕ:=
  Fin.addCases (fun _=>R) (fun k=>rank (finProdFinEquiv.symm k).2)

def rankedBlockEquiv {K:ℕ} {T:Type} (rank:Fin K→ℕ) (e:(∀i,Fin (rank i))≃T) (R P J:ℕ):
    (∀i:Fin (P+J*K),Fin (rankedBlockRadix rank R P J i))≃
      ((Fin P→Fin R)×(Fin J→T)) where
  toFun x:=⟨fun i=>Fin.cast (by simp [rankedBlockRadix]) (x (Fin.castAdd _ i)),
    fun j=>e fun i=>Fin.cast
      (by rw [rankedBlockRadix,Fin.addCases_right,Equiv.symm_apply_apply]) (x (Fin.natAdd P (finProdFinEquiv (j,i))))⟩
  invFun y i:=Fin.addCases
    (fun j=>Fin.cast (by simp [rankedBlockRadix]) (y.1 j))
    (fun k=>Fin.cast (by simp [rankedBlockRadix]) ((e).symm
      (y.2 (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2)) i
  left_inv x:=by
    funext i
    refine Fin.addCases (fun j=>?_) (fun k=>?_) i
    · simp
    · apply Fin.ext
      simp only [Fin.addCases_right,Fin.val_cast]
      rw [Equiv.symm_apply_apply]
      simp only [Fin.val_cast]
      let f:Fin (J*K)→ℕ:=fun l=>(x (Fin.natAdd P l)).val
      change f (finProdFinEquiv (finProdFinEquiv.symm k))=f k
      rw [Equiv.apply_symm_apply]
  right_inv y:=by
    apply Prod.ext
    · funext i;simp
    · funext j
      apply (e).symm.injective
      rw [Equiv.symm_apply_apply]
      funext i;apply Fin.ext;dsimp only;rw [Fin.addCases_right]
      simp only [Fin.val_cast]
      let f:Fin J×Fin K→ℕ:=fun z=>((e).symm (y.2 z.1) z.2).val
      change f (finProdFinEquiv.symm (finProdFinEquiv (j,i)))=f (j,i)
      rw [Equiv.symm_apply_apply]


def crossRadix (b:Fin d→ℕ) (N:ℕ):Fin (d+(d+1))→ℕ:=Fin.addCases b (pointRadix b N)

def crossEquiv (b:Fin d→ℕ) (N:ℕ):
    (∀i:Fin (d+(d+1)),Fin (crossRadix b N i))≃CrossIndex b (Fin N) where
  toFun x:=⟨fun i=>Fin.cast (by simp [crossRadix]) (x (Fin.castAdd _ i)),
      pointEquiv b N fun i=>Fin.cast (by simp [crossRadix]) (x (Fin.natAdd d i))⟩
  invFun y i:=Fin.addCases
    (fun j=>Fin.cast (by simp [crossRadix]) (y.1 j))
    (fun k=>Fin.cast (by simp [crossRadix]) ((pointEquiv b N).symm y.2 k)) i
  left_inv x:=by
    funext i
    refine Fin.addCases (fun j=>?_) (fun k=>?_) i
    · simp
    · apply Fin.ext
      simp only [Fin.addCases_right,Fin.val_cast]
      rw [Equiv.symm_apply_apply]
      rfl
  right_inv y:=by
    apply Prod.ext
    · funext i;simp
    · apply (pointEquiv b N).symm.injective
      rw [Equiv.symm_apply_apply]
      funext i;apply Fin.ext;dsimp only;rw [Fin.addCases_right];rfl

def rawFieldsEquiv (b:Fin d→ℕ) (R N:ℕ):
    ((Fin 1→Fin R)×(Fin 1→GridIndex b×Fin N))≃RawIndex (Fin R) (Fin N) b where
  toFun p:=⟨p.1 0,p.2 0⟩
  invFun p:=⟨fun _=>p.1,fun _=>p.2⟩
  left_inv p:=by apply Prod.ext <;> funext x <;> have h:x=0:=Subsingleton.elim _ _ <;> rw [h]
  right_inv _:=rfl

def withinFieldsEquiv (b:Fin d→ℕ) (R N:ℕ):
    ((Fin 1→Fin R)×(Fin 2→GridIndex b×Fin N))≃WithinIndex (Fin R) (Fin N) b where
  toFun p:=⟨p.1 0,p.2 0,p.2 1⟩
  invFun p:=⟨fun _=>p.1,fun i=>if i=0 then p.2.1 else p.2.2⟩
  left_inv p:=by
    apply Prod.ext
    · funext x;have h:x=0:=Subsingleton.elim _ _;rw [h]
    · funext i;fin_cases i <;> rfl
  right_inv _:=rfl

def crossFieldsEquiv (b:Fin d→ℕ) (R N a:ℕ):
    ((Fin 2→Fin R)×(Fin a→CrossIndex b (Fin N)))≃(Fin R×Fin R×(Fin a→CrossIndex b (Fin N))) where
  toFun p:=⟨p.1 0,p.1 1,p.2⟩
  invFun p:=⟨fun i=>if i=0 then p.1 else p.2.1,p.2.2⟩
  left_inv p:=by
    apply Prod.ext
    · funext i;fin_cases i <;> rfl
    · rfl
  right_inv _:=rfl

def rawRankEquiv (b:Fin d→ℕ) (R N:ℕ):(∀i:Fin (1+1*(d+1)),Fin (blockRadix b R N 1 1 i))≃RawIndex (Fin R) (Fin N) b :=
  (blockEquiv b R N 1 1).trans (rawFieldsEquiv b R N)
def withinRankEquiv (b:Fin d→ℕ) (R N:ℕ):(∀i:Fin (1+2*(d+1)),Fin (blockRadix b R N 1 2 i))≃WithinIndex (Fin R) (Fin N) b :=
  (blockEquiv b R N 1 2).trans (withinFieldsEquiv b R N)
def crossRankEquiv (b:Fin d→ℕ) (R N a:ℕ):(∀i:Fin (2+a*(d+(d+1))),Fin (rankedBlockRadix (crossRadix b N) R 2 a i))≃(Fin R×Fin R×(Fin a→CrossIndex b (Fin N))) :=
  (rankedBlockEquiv (crossRadix b N) (crossEquiv b N) R 2 a).trans (crossFieldsEquiv b R N a)

-- Each cross pair shares one final-column coordinate, exactly as CrossIndex.
theorem crossRank_pos (R N a:ℕ) (hR:0<R) (hN:0<N) (hb:∀i,0<b i)
    (k:Fin (2+a*(d+(d+1)))):0<rankedBlockRadix (crossRadix b N) R 2 a k:=by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) k
  · simpa [rankedBlockRadix] using hR
  · simp only [rankedBlockRadix,Fin.addCases_right]
    refine Fin.addCases (fun i=>?_) (fun i=>?_) (finProdFinEquiv.symm j).2
    · simpa [crossRadix] using hb i
    · simp only [crossRadix,Fin.addCases_right]
      refine Fin.lastCases ?_ (fun z=>?_) i
      · simpa [pointRadix] using hN
      · simpa [pointRadix] using hb z

theorem enumerates_raw (R N:ℕ) (hR:0<R) (hN:0<N) (hb:∀i,0<b i)
    (q:RawIndex (Fin R) (Fin N) b):
    ∃! n:ℕ,n<LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 1)) ∧
       ∀j,((LocalOdometer.iterate (LocalOdometer.initialState (blockRadix b R N 1 1)) n).1 j).length=
          ((rawRankEquiv b R N).symm q j).val:=by
  exact LocalOdometer.exhaustive_digits _ (blockRadix_pos R N 1 1 hR hN hb) _

theorem enumerates_within (R N:ℕ) (hR:0<R) (hN:0<N) (hb:∀i,0<b i)
    (q:WithinIndex (Fin R) (Fin N) b):
    ∃! n:ℕ,n<LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 2)) ∧
       ∀j,((LocalOdometer.iterate (LocalOdometer.initialState (blockRadix b R N 1 2)) n).1 j).length=
          ((withinRankEquiv b R N).symm q j).val:=by
  exact LocalOdometer.exhaustive_digits _ (blockRadix_pos R N 1 2 hR hN hb) _

theorem enumerates_cross (R N a:ℕ) (hR:0<R) (hN:0<N) (hb:∀i,0<b i)
    (q:Fin R×Fin R×(Fin a→CrossIndex b (Fin N))):
    ∃! n:ℕ,n<LocalOdometer.capacity (LocalOdometer.initialState (rankedBlockRadix (crossRadix b N) R 2 a)) ∧
       ∀j,((LocalOdometer.iterate (LocalOdometer.initialState (rankedBlockRadix (crossRadix b N) R 2 a)) n).1 j).length=
          ((crossRankEquiv b R N a).symm q j).val:=by
  exact LocalOdometer.exhaustive_digits _ (crossRank_pos R N a hR hN hb) _


end SharpSparseBases.Algorithm.Binary.GridJobs
