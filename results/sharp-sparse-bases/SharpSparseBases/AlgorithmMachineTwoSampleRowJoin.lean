module
public import SharpSparseBases.AlgorithmMachineTwoSampleRowSource

/-! Actual unary selected prefix to physical bitmap, then the genuine
source row scanner. The computed bitmap has a single statically
aliased owner shared by both machines, with no host-level injection.
Dense literal table and source marks are retained. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoSampleRowJoin
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev Bank:=PrefixMask.Bank⊕GreedyRows.Bank
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | prefixMask (p:PrefixMask.Phase) | reset | scan (p:GreedyRows.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def maskOwner:PrefixMask.Bank:=.set .mask
def selectedOwner:GreedyRows.Bank:=.row (.site .selected)
def prefixLayout:Layout PrefixMask.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def scanSlot (j:GreedyRows.Bank):Bank:=if j=selectedOwner then .inl maskOwner else .inr j
def scanLayout:Layout GreedyRows.Alphabet Alphabet:=⟨⟨scanSlot,by
  intro a b h
  by_cases ha:a=selectedOwner <;> by_cases hb:b=selectedOwner
  · exact ha.trans hb.symm
  · simp [scanSlot,ha,hb] at h
  · simp [scanSlot,ha,hb] at h
  · simpa [scanSlot,ha,hb] using h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .prefixMask p=>relocate prefixLayout Phase.prefixMask (fun _=>.reset) (PrefixMask.machine p)
  | .reset=>.load (fun _=>none) (.goto fun _=>.scan .next)
  | .scan p=>relocate scanLayout Phase.scan (fun _=>.done) (GreedyRows.machine p)
  | .done=>.halt
def owners (a:PrefixMask.Bank→List Bool) (b:GreedyRows.Bank→List Bool):Bank→List Bool
  | .inl j=>a j | .inr j=>if j=selectedOwner then [] else b j
def input (pre:List ℕ) (R C N t:ℕ) (I M:List Bool):Cfg:=
  ⟨some (.prefixMask .next),none,owners (PrefixMask.input pre N).stk (GreedyRows.input R C N t I M []).stk⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | prefixMask p=>rw [machine,relocate_calls];exact (PrefixMask.stack_calls p).trans (by decide)
  | scan p=>rw [machine,relocate_calls];exact GreedyRows.stack_calls p
  | _=>decide
theorem parked_scan_eq (R C N t:ℕ) (I M sel:List Bool) (j:GreedyRows.Bank) (h:j≠selectedOwner):
    (GreedyRows.input R C N t I M []).stk j=(GreedyRows.input R C N t I M sel).stk j:=by
  cases j with
  | row j=>cases j with
    | site j=>cases j with
      | selected=>exact (h rfl).elim
      | read side b=>cases side <;> rfl
      | saved=>rfl
    | _=>rfl
  | _=>rfl
theorem mask_run (pre:List ℕ) (R C N t:ℕ) (I M sel:List Bool) (n:ℕ)
    (h:Ticks (TM2.step PrefixMask.machine) n (PrefixMask.input pre N) (PrefixMask.output sel)):
    Ticks (TM2.step machine) (n+1) (input pre R C N t I M)
      ⟨some (.scan .next),none,owners (PrefixMask.output sel).stk (GreedyRows.input R C N t I M []).stk⟩:=by
  have hrel:Related prefixLayout Phase.prefixMask (fun _=>.reset) (PrefixMask.input pre N) (input pre R C N t I M):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change ((PrefixMask.input pre N).stk j).map id=_;rw [List.map_id]
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next prefixLayout Phase.prefixMask (fun _=>.reset)
    PrefixMask.machine machine (fun _=>rfl) h hrel
  have he:u=owners (PrefixMask.output sel).stk (GreedyRows.input R C N t I M []).stk:=by
    funext j;cases j with
    | inl j=>have e:=congrFun hp j;change (u (.inl j)).map id=_ at e;rw [List.map_id] at e;exact e
    | inr j=>exact huf _ (by intro k e;cases e)
  subst u
  exact ticks_join hu (ticks_one rfl)
theorem scan_run (R C N t:ℕ) (I M sel:List Bool) (n:ℕ) (z:GreedyRows.Cfg)
    (h:Ticks (TM2.step GreedyRows.machine) n (GreedyRows.input R C N t I M sel) z)
    (hz:z.l=none) (hv:z.var=none):
    ∃ u,Ticks (TM2.step machine) (n+1)
      ⟨some (.scan .next),none,owners (PrefixMask.output sel).stk (GreedyRows.input R C N t I M []).stk⟩
      ⟨none,none,u⟩ ∧ project scanLayout u=z.stk:=by
  have hrel:Related scanLayout Phase.scan (fun _=>.done) (GreedyRows.input R C N t I M sel)
    ⟨some (.scan .next),none,owners (PrefixMask.output sel).stk (GreedyRows.input R C N t I M []).stk⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (owners (PrefixMask.output sel).stk (GreedyRows.input R C N t I M []).stk (scanSlot j)).map id=_
    rw [List.map_id]
    by_cases e:j=selectedOwner
    · subst j;rfl
    · rw [scanSlot,ite_eq_right e,owners,ite_eq_right e]
      exact parked_scan_eq R C N t I M sel j e
  have he:z=⟨none,none,z.stk⟩:=by cases z;simp_all
  rw [he] at h
  obtain ⟨u,hu,hp,_⟩:=halt_to_next scanLayout Phase.scan (fun _=>.done) GreedyRows.machine machine (fun _=>rfl) h hrel
  exact ⟨u,ticks_join hu (ticks_one rfl),hp⟩
open TwoSampleRowSource
variable {N R r b:ℕ}
theorem actual_sample_rows (T:TwoTable R r N) (w:Fin b→Fin N) (t:ℕ):
    let I:=DenseRowRead.dense (available T)
    let M:=DenseRowRead.markedDense (available T) (marks T)
    let sel:=Bitmap.mask (Finset.univ.image w)
    let U:=selectRows (twoRowCover T w) (t:ℚ)
    ∃ n≤((((List.ofFn w).map Fin.val)).map (fun j=>4*j+6)).sum+GreedyRows.polynomial R r N t+4,
      ∃ u,Ticks (TM2.step machine) n (input (((List.ofFn w).map Fin.val)) R r N t I M) ⟨none,none,u⟩ ∧
      project scanLayout u=(GreedyRows.output R (R*r) N r t I M sel
        (Bitmap.mask (coveredRows (twoRowCover T w) U)) (Bitmap.mask U)).stk:=by
  intro I M sel U
  have hm:=PrefixMask.encoded_source (List.ofFn w)
  rw [TwoSampleRowSource.selected_mask] at hm
  change Ticks (TM2.step PrefixMask.machine) (((((List.ofFn w).map Fin.val)).map (fun j=>4*j+6)).sum+2)
    (PrefixMask.input (((List.ofFn w).map Fin.val)) N) (PrefixMask.output sel) at hm
  have h1:=mask_run (((List.ofFn w).map Fin.val)) R r N t I M sel _ hm
  let bs:=GreedyRows.sourceBlocks (available T) (marks T)
  obtain ⟨n,hn,h2⟩:=GreedyRows.encoded N r t bs sel (Bitmap.mask_length _) (GreedyRows.source_shape _ _)
  have hlen:bs.length=R:=by simp [bs,GreedyRows.sourceBlocks]
  have hi:GreedyRows.flatI bs=I:=GreedyRows.source_flatI _ _
  have hM:GreedyRows.flatM bs=M:=GreedyRows.source_flatM _ _
  have hs:GreedyRows.scan sel t (List.replicate r false) bs=(Bitmap.mask (coveredRows (twoRowCover T w) U),Bitmap.mask U):=actual_scan T w t
  simp only [hlen,hi,hM,hs] at h2 hn
  obtain ⟨u,h3,hp⟩:=scan_run R r N t I M sel n _ h2 rfl rfl
  exact ⟨_,by have hh:=hn.trans (GreedyRows.initial_price R r N t);omega,u,ticks_join h1 h3,hp⟩
end SharpSparseBases.Algorithm.Binary.TwoSampleRowJoin
