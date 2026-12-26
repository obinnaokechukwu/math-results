module
public import SharpSparseBases.AlgorithmMachineGridRawClassTicks
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRawClassPrepare
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker
open CountedTapeShuttle (TapeCfg)
noncomputable section
instance {d:ℕ}:Inhabited (Phase d):=⟨.done⟩
deriving instance Fintype for Phase
private theorem stmt_support {d:ℕ} (q:Stmt d):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d:ℕ):∃ S,TM1.Supports (tr (machine d)) S:=by
  have h:TM2.Supports (machine d) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports (machine d) h⟩

def counts {d:ℕ} (sizes:Fin (d+2)→ℕ) (C T:ℕ) (i:Fin (d+4)):ℕ:=
  if h:i.val<d+2 then sizes ⟨i.val,h⟩ else if i.val=d+2 then C else T
def inputs {d:ℕ} (a:GridRawClassProvisionLink.Bank d→List Bool) (C T:ℕ):Bank d→List Bool
 | .core (.provision (.prep (.axis (.size _)))) | .core (.provision (.prep .targets)) | .core (.provision (.prep .quota))=>[]
 | .core k=>a k | .targets=>List.replicate C true | .quota=>List.replicate T true | _=>[]
theorem inputs_dest {d:ℕ} (a:GridRawClassProvisionLink.Bank d→List Bool) (C T:ℕ) (i:Fin (d+4)):inputs a C T (dest i)=[]:=by
  by_cases h:i.val < d+2 <;> by_cases h2:i.val=d+2 <;> simp [dest,inputs,h,h2,GridRawClassProvisionLink.sizeOwner,GridRawClassProvisionLink.targetCountOwner,GridRawClassProvisionLink.quotaOwner]
theorem inputs_source {d:ℕ} (a:GridRawClassProvisionLink.Bank d→List Bool) (sizes:Fin (d+2)→ℕ) (C T:ℕ)
    (ha:∀i,a (GridRawClassProvisionLink.classRawAxis i)=List.replicate (sizes i) true) (i:Fin (d+4)):
    inputs a C T (source i)=List.replicate (counts sizes C T i) true:=by
  by_cases h:i.val < d+2 <;> by_cases h2:i.val=d+2 <;> simp [source,inputs,counts,h,h2,GridRawClassProvisionLink.classRawAxis,←ha]
theorem inputs_frame {d:ℕ} (a:GridRawClassProvisionLink.Bank d→List Bool) (C T:ℕ) (k:GridRawClassProvisionLink.Bank d)
    (h:∀i,Bank.core k≠dest i):inputs a C T (.core k)=a k:=by
  cases k with
  | classData k=>rfl
  | provision k=>cases k with
    | grid k=>rfl
    | prep k=>cases k with
      | axis k=>cases k with
        | size i=>exact False.elim (h ⟨i.val,by omega⟩ (by simp [dest,GridRawClassProvisionLink.sizeOwner,i.isLt]))
        | _=>rfl
      | targets=>exact False.elim (h ⟨d+2,by omega⟩ (by simp [dest,GridRawClassProvisionLink.targetCountOwner]))
      | quota=>exact False.elim (h ⟨d+3,by omega⟩ (by simp [dest,GridRawClassProvisionLink.quotaOwner]))
      | _=>rfl
theorem filled_view {d:ℕ} (a:GridRawClassProvisionLink.Bank d→List Bool) (sizes:Fin (d+2)→ℕ) (C T:ℕ)
    (hs:∀i,a (GridRawClassProvisionLink.sizeOwner i)=List.replicate (sizes i) false)
    (hC:a (GridRawClassProvisionLink.targetCountOwner d)=List.replicate C false)
    (hT:a (GridRawClassProvisionLink.quotaOwner d)=List.replicate T false):
    project (coreLayout d) (filled (inputs a C T) (counts sizes C T) (d+4))=a:=by
  funext k
  change (filled (inputs a C T) (counts sizes C T) (d+4) (.core k)).map id=_
  rw [List.map_id]
  by_cases h:∃i,Bank.core k=dest i
  · obtain ⟨i,hi⟩:=h
    rw [hi,filled_dest,ite_eq_left i.isLt]
    by_cases hb:i.val < d+2 <;> by_cases hc:i.val=d+2
    all_goals simp [dest,counts,hb,hc] at hi ⊢
    all_goals first | (rw [hi];exact (hs _).symm) | (rw [hi];exact hC.symm) | (rw [hi];exact hT.symm)
  · rw [filled_frame _ _ _ _ (by simpa using h),inputs_frame _ _ _ _ (by simpa using h)]
theorem joined {d:ℕ} (a b:GridRawClassProvisionLink.Cfg d) (n:ℕ)
    (ha:a.l=some (.classData (.prep (.copy (.read true))))) (hv:a.var=none)
    (hb:b.l=none) (hz:b.var=none) (ht:Ticks (TM2.step (GridRawClassProvisionLink.machine d)) n a b)
    (sizes:Fin (d+2)→ℕ) (C T:ℕ)
    (hx:∀i,a.stk (GridRawClassProvisionLink.classRawAxis i)=List.replicate (sizes i) true)
    (hs:∀i,a.stk (GridRawClassProvisionLink.sizeOwner i)=List.replicate (sizes i) false)
    (hC:a.stk (GridRawClassProvisionLink.targetCountOwner d)=List.replicate C false)
    (hT:a.stk (GridRawClassProvisionLink.quotaOwner d)=List.replicate T false):
    let s:=inputs a.stk C T
    let ct:=counts sizes C T
    ∃ out:Cfg d,Ticks (TM2.step (machine d)) (copyPrice ct (d+4)+n+1)
      ⟨some (beginAt d 0),none,s⟩ out ∧ out.l=none ∧ out.var=none ∧ project (coreLayout d) out.stk=b.stk ∧
      out.stk .targets=List.replicate C true ∧ out.stk .quota=List.replicate T true:=by
  intro s ct
  have hcopy:=copies s ct (inputs_source a.stk sizes C T hx) (inputs_dest a.stk C T) rfl rfl (d+4) (by omega)
  have hrel:Related (coreLayout d) Phase.run (fun _=>.done) a ⟨some (beginAt d (d+4)),none,filled s ct (d+4)⟩:=by
    refine ⟨by simp [Label,beginAt,ha],hv.symm,filled_view a.stk sizes C T hs hC hT⟩
  have hbe:b=⟨none,none,b.stk⟩:=by cases b;simp_all
  have ht':Ticks (TM2.step (GridRawClassProvisionLink.machine d)) n a ⟨none,none,b.stk⟩:=by rw [←hbe];exact ht
  obtain ⟨z,h,zp,zf⟩:=halt_to_next (coreLayout d) Phase.run (fun _=>.done) (GridRawClassProvisionLink.machine d) (machine d) (fun _=>rfl) ht' hrel
  have hdone:TM2.step (machine d) (⟨some .done,none,z⟩:Cfg d)=some ⟨none,none,z⟩:=rfl
  have htar':∀i:Fin (d+4),Bank.targets≠dest i:=by intro i;unfold dest;by_cases hb:i.val < d+2 <;> by_cases hc:i.val=d+2 <;> simp [hb,hc]
  have hquo':∀i:Fin (d+4),Bank.quota≠dest i:=by intro i;unfold dest;by_cases hb:i.val < d+2 <;> by_cases hc:i.val=d+2 <;> simp [hb,hc]
  refine ⟨⟨none,none,z⟩,ticks_join (ticks_join hcopy h) (ticks_one hdone),rfl,rfl,zp,?_,?_⟩
  · change z .targets=List.replicate C true
    rw [zf Bank.targets (by intro k e;change Bank.targets=Bank.core k at e;cases e)]
    change filled s ct (d+4) .targets=_
    rw [filled_frame _ _ _ _ htar'];rfl
  · change z .quota=List.replicate T true
    rw [zf Bank.quota (by intro k e;change Bank.quota=Bank.core k at e;cases e)]
    change filled s ct (d+4) .quota=_
    rw [filled_frame _ _ _ _ hquo'];rfl
end
end SharpSparseBases.Algorithm.Binary.GridRawClassPrepare
