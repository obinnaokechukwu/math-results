module
public import SharpSparseBases.AlgorithmMachineGridRT
public import SharpSparseBases.AlgorithmMachineAuxiliaryPhysicalVerified
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRT
noncomputable section
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker
open CountedTapeShuttle (TapeCfg)
namespace Phase
deriving instance Fintype for GridRT.Phase
end Phase
instance :Inhabited Phase:=⟨.done⟩
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support :∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+3*(2*(L+3*T)+3))
theorem ordinary_run (x y:Cfg) (n L T:ℕ) (h:Ticks (TM2.step machine) n x y) (hn:n≤T) (hL:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock L T,TrCfg y z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run machine h (packedTape_related _ _ hL) _ 3 hL stack_calls
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold tapeClock
  exact Nat.mul_le_mul hn (by omega)
def inputP (w R T:ℕ):ℕ:=w+R+T
theorem input_bound (w R T:ℕ):Bounded (input w R T).stk (inputP w R T):=by
  intro k
  cases k with
  | power k=>cases k with
    | inr b=>cases b <;> simp [input,cfg,owners,FixedPower.owners]
    | inl k=>cases k <;> simp [input,cfg,owners,FixedPower.owners]
  | R=>simp [input,cfg,owners,inputP];omega
  | T=>simp [input,cfg,owners,inputP]
  | zero=>simp [input,cfg,owners,inputP,bits_length];omega
  | _=>simp [input,cfg,owners,inputP]
theorem encoded_one_tape (w R T:ℕ) (hR:R<2^w) (hT:T<2^w) (hRT:R*T<2^w):
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock (inputP w R T) (price w R T),
      TrCfg (output w R T) z ∧ Ticks (TM1.step (tr machine)) t (packedTape (inputP w R T) (input w R T)) z:=by
  obtain ⟨n,hn,h⟩:=encoded w R T hR hT hRT
  exact ordinary_run _ _ n _ _ h hn (input_bound w R T)
theorem price_mono {w R T W P Q:ℕ} (hw:w≤W) (hr:R≤P) (ht:T≤Q):
    price w R T≤price W P Q:=by
  unfold price FixedPower.clock FixedPower.roundClock
  gcongr
end
end SharpSparseBases.Algorithm.Binary.GridRT
