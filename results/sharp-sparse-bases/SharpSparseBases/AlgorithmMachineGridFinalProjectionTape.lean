module
public import SharpSparseBases.AlgorithmMachineGridFinalProjection
public import SharpSparseBases.AlgorithmMachineWeightedMaskFactorsClock
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
deriving instance Fintype for CellMaskRecount.Phase
deriving instance Fintype for CellAddressRecount.Phase
deriving instance Fintype for GridSiteEval.Phase
deriving instance Fintype for GridSiteClean.Phase
deriving instance Fintype for GridSiteLoop.Phase
deriving instance Fintype for GridProjectedClean.Phase
deriving instance Fintype for GridProjectedStage.Phase
deriving instance Fintype for GridProjectedLoop.Phase
deriving instance Fintype for GridSiteProjectionJoin.Phase
deriving instance Fintype for GridFinalProjection.Phase
namespace GridFinalProjection
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
instance {H:ℕ}:Inhabited (Phase H):=⟨.done⟩
private theorem stmt_support {H:ℕ} (q:Stmt H):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support {H:ℕ} (hH:0<H):∃ S,TM1.Supports (tr (machine hH)) S:=by
  have h:TM2.Supports (machine hH) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports (machine hH) h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+5*(2*(L+5*T)+3))
theorem ordinary_run {H:ℕ} (hH:0<H) (a b:Cfg H) (n L T:ℕ)
    (h:Ticks (TM2.step (machine hH)) n a b) (hn:n≤T) (hL:Bounded a.stk L):
    ∃ z:TapeCfg Alphabet (Phase H) Reg,∃ t≤tapeClock L T,TrCfg b z ∧
      Ticks (TM1.step (tr (machine hH))) t (packedTape L a) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run (machine hH) h (packedTape_related _ _ hL) _ 5 hL (stack_calls hH)
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold tapeClock
  exact Nat.mul_le_mul hn (by omega)
end GridFinalProjection
end
end SharpSparseBases.Algorithm.Binary
