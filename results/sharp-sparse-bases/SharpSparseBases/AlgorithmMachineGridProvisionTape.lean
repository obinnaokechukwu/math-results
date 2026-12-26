module
public import SharpSparseBases.AlgorithmMachineGridProvisionClock
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
namespace GridProvision
deriving instance Fintype for Phase
end GridProvision
namespace GridProvisionJoin
deriving instance Fintype for Phase
instance {d:ℕ}:Inhabited (Phase d):=⟨.done⟩
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker
open CountedTapeShuttle (TapeCfg)
private theorem stmt_support {d:ℕ} (q:Stmt d):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d:ℕ):∃ S,TM1.Supports (tr (machine d)) S:=by
  have h:TM2.Supports (machine d) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports (machine d) h⟩
theorem ordinary_run {d:ℕ} (a b:Cfg d) (n L T:ℕ) (h:Ticks (TM2.step (machine d)) n a b) (hn:n≤T) (hL:Bounded a.stk L):
    ∃ z:TapeCfg Alphabet (Phase d) Reg,∃ t≤GridFinalProjection.tapeClock L T,TrCfg b z ∧
      Ticks (TM1.step (tr (machine d))) t (packedTape L a) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run (machine d) h (packedTape_related _ _ hL) _ 5 hL (stack_calls d)
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold GridFinalProjection.tapeClock
  exact Nat.mul_le_mul hn (by omega)
theorem input_bound {d:ℕ} (sizes:Fin (d+2)→ℕ) (axes:Fin (d+2)→List ℕ) (C T W:ℕ)
    (inc dense:List Bool) (hs:∀i,sizes i≤W) (ha:∀i,(axes i).length≤W) (hv:∀i,∀x∈axes i,x≤W)
    (hC:C≤W) (hT:T≤W) (hi:inc.length≤W) (hd:dense.length≤W^(d+2)):
    Bounded (owners (GridProvision.inputOwners sizes axes C T inc dense)) (GridFinalProjection.inputP (d+2) W):=by
  intro k;cases k with
  | grid j=>simp [owners]
  | prep j=>cases j with
    | axis j=>cases j with
      | size i=>have hh:=hs i;simp [owners,GridProvision.inputOwners,GridAxisPrepare.owners,GridAxisPrepare.tokens,GridFinalProjection.inputP];omega
      | axis i=>
        have h:=GridFinalProjection.axis_wire_bound (axes i) W (ha i) (hv i)
        cases he:GridAxisPrepare.edge i <;> simp [owners,GridProvision.inputOwners,GridAxisPrepare.owners,GridAxisPrepare.inWires,he,GridFinalProjection.inputP] ; omega
      | _=>simp [owners,GridProvision.inputOwners,GridAxisPrepare.owners]
    | targets | quota | incidence | dense=>simp [owners,GridProvision.inputOwners,GridProvision.tokens,GridFinalProjection.inputP] ; omega
    | prod j | fan j=>simp [owners,GridProvision.inputOwners]
end GridProvisionJoin
end
end SharpSparseBases.Algorithm.Binary
