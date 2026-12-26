module
public import SharpSparseBases.AlgorithmMachineGridPreparedSource
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRawClassPrepare
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker
open CountedTapeShuttle (TapeCfg)

def keep {d:ℕ} (keepQuota:Bool):Bank d→Bool
 | .targets=>true | .quota=>keepQuota
 | .core (.classData (.axis _)) | .core (.classData (.radix _)) | .core (.classData .unit) | .core (.classData .target)=>true
 | .core (.classData (.static .residual)) | .core (.classData (.static .incidence))
 | .core (.classData (.static .zeroNum)) | .core (.classData (.static .zeroCount))=>true
 | _=>false

theorem rearm_after {d:ℕ} (keepQuota:Bool) (a b:Cfg d) (t L:ℕ) (h:Ticks (TM2.step (machine d)) t a b)
    (hL:Bounded a.stk L):
    let slots:=FiniteDrain.scratchSlots (keep (d:=d) keepQuota)
    ∃ n≤Fintype.card (Bank d)*(L+5*t+1)+1,∃ z,
      Ticks (TM2.step (FiniteDrain.machine slots)) n
        (FiniteDrain.cfg (some (FiniteDrain.start (Fintype.card (FiniteDrain.Scratch (keep (d:=d) keepQuota))))) b.var b.stk) z ∧
      z.l=none ∧ z.var=none ∧ ∀ k,z.stk k=if keep keepQuota k then b.stk k else []:=by
  obtain ⟨n,hn,z,hz,hl,hv,hk⟩:=FiniteDrain.actual_clear_after (keep (d:=d) keepQuota) (machine d) a b t L 5 h hL (stack_calls d)
  exact ⟨n,by simpa [Nat.mul_comm 5 t] using hn,z,hz,hl,hv,hk⟩

theorem rearm_raw_words {d:ℕ} (keepQuota:Bool) (s z:Bank d→List Bool)
    (h:∀k,z k=if keep keepQuota k then s k else []):
    (∀i:Fin (d+2),z (.core (.classData (.axis i)))=s (.core (.classData (.axis i)))) ∧
    (∀i:Fin (d+2),z (.core (.classData (.radix i)))=s (.core (.classData (.radix i)))) ∧
    z (.core (.classData .unit))=s (.core (.classData .unit)) ∧
    z (.core (.classData .target))=s (.core (.classData .target)) ∧
    z (.core (.classData (.static .residual)))=s (.core (.classData (.static .residual))) ∧
    z (.core (.classData (.static .incidence)))=s (.core (.classData (.static .incidence))) ∧
    z (.core (.classData (.static .zeroNum)))=s (.core (.classData (.static .zeroNum))) ∧
    z (.core (.classData (.static .zeroCount)))=s (.core (.classData (.static .zeroCount))) ∧
    z .targets=s .targets ∧ z .quota=(if keepQuota then s .quota else []) ∧
    (∀i:Fin (d+4),z (dest i)=[]) ∧
    (∀i:Fin d,z (.core (GridRawClassProvisionLink.chosenOwner i))=[]) ∧
    z (.core (GridRawClassProvisionLink.classDenseOwner d))=[] ∧
    z (.core (GridRawClassProvisionLink.finalIOwner d))=[] ∧
    z (.core (GridRawClassProvisionLink.finalMarkOwner d))=[] ∧
    z (.core (GridRawClassProvisionLink.finalMarkedDenseOwner d))=[] ∧ z .saved=[] ∧ z .rev=[]:=by
  refine ⟨fun _=>h _,fun _=>h _,h _,h _,h _,h _,h _,h _,h _,h _,?_,fun _=>h _,h _,h _,h _,h _,h _,h _⟩
  intro i
  rw [h]
  by_cases hb:i.val < d+2 <;> by_cases hc:i.val=d+2 <;>
    simp [dest,keep,hb,hc,GridRawClassProvisionLink.sizeOwner,GridRawClassProvisionLink.targetCountOwner,GridRawClassProvisionLink.quotaOwner]

theorem ordinary_run {d:ℕ} (a b:Cfg d) (n L T:ℕ) (h:Ticks (TM2.step (machine d)) n a b) (hn:n≤T) (hL:Bounded a.stk L):
    ∃ z:TapeCfg Alphabet (Phase d) Reg,∃ t≤GridFinalProjection.tapeClock L T,TrCfg b z ∧
      Ticks (TM1.step (tr (machine d))) t (packedTape L a) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run (machine d) h (packedTape_related _ _ hL) _ 5 hL (stack_calls d)
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold GridFinalProjection.tapeClock
  exact Nat.mul_le_mul hn (by omega)
end SharpSparseBases.Algorithm.Binary.GridRawClassPrepare
