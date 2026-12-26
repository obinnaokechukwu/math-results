module
public import SharpSparseBases.AlgorithmMachinePrefixControllerSource

/-! Standard one-tape compiler for the real producer/prefix loop.
This is compositional: finite producer code, actual physical round
executions and actual source initial bound are premises. No assumption
that an unspecified numerical cost equals an ordinary-machine runtime. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PrefixController
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
set_option synthInstance.maxSize 1000
def phaseCode {P:Type}:Phase P→CopyWord.Phase ⊕ P ⊕ PrefixSelect.Phase ⊕ Fin 3
  | .copy p=>.inl p
  | .producer p=>.inr (.inl p)
  | .select p=>.inr (.inr (.inl p))
  | .next=>.inr (.inr (.inr 0))
  | .reset=>.inr (.inr (.inr 1))
  | .done=>.inr (.inr (.inr 2))
theorem phaseCode_inj {P:Type}:Function.Injective (@phaseCode P):=by intro a b h;cases a <;> cases b <;> simp_all [phaseCode]
instance {P:Type} [Finite P]:Finite (Phase P):=Finite.of_injective phaseCode phaseCode_inj
noncomputable instance {P:Type} [Finite P]:Fintype (Phase P):=Fintype.ofFinite (Phase P)
instance {P:Type}:Inhabited (Phase P):=⟨.done⟩
variable {B P:Type} [DecidableEq B] [Fintype B] [Finite P]
  (lay:ProducerLayout B) (dest:Bank B)
  (hd:dest≠.remaining ∧ dest≠.copySaved ∧ dest≠.copyReverse)
  (producer:P→TM2.Stmt (fun _:B=>Bool) P Register) (start:P)
omit [DecidableEq B] [Fintype B] in
private theorem stmt_support (q:Stmt B P):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
omit [Fintype B] in
theorem finite_support:∃ S,TM1.Supports (tr (machine lay dest hd producer start)) S:=by
  have h:TM2.Supports (machine lay dest hd producer start) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def ordinaryClock (L C k:ℕ) (bound:ℕ→ℕ):ℕ:=
  let T:=((List.range k).map bound).sum+2
  T*(1+C*(2*(L+T*C)+3))
omit [Fintype B] [Finite P] in
theorem execute_rounds_one_tape (I:ℕ→(Bank B→List Bool)→Prop) (bound:ℕ→ℕ)
    (k L C:ℕ) (s:Bank B→List Bool) (r:Register)
    (hi:I k s) (hrem:∀ k s,I k s→s .remaining=List.replicate k false)
    (hstep:∀ k s r,I (k+1) s→∃ n≤bound k,∃ u,
      Ticks (TM2.step (machine lay dest hd producer start)) n (active .next r s) (active .next none u) ∧ I k u)
    (hs:Bounded s L) (hC:4≤C) (hp:∀ p,stackCalls (producer p)≤C):
    ∃ u,∃ z:TapeCfg (@Alphabet B) (Phase P) Register,∃ n≤ordinaryClock L C k bound,
      I 0 u ∧ TrCfg ⟨none,none,u⟩ z ∧
      Ticks (TM1.step (tr (machine lay dest hd producer start))) n
        (packedTape L (active (.next : Phase P) r s)) z := by
  obtain ⟨n,hn,u,ht,hu⟩:=execute_rounds lay dest hd producer start I bound k s r hi hrem hstep
  obtain ⟨z,m,hm,hr,hS⟩:=translate_run (machine lay dest hd producer start) ht
    (packedTape_related _ _ hs) L C hs (stack_calls lay dest hd producer start C hC hp)
  refine ⟨u,z,m,hm.trans ?_,hu,hr,hS⟩
  unfold ordinaryClock
  exact Nat.mul_le_mul hn (by gcongr)
end SharpSparseBases.Algorithm.Binary.PrefixController
