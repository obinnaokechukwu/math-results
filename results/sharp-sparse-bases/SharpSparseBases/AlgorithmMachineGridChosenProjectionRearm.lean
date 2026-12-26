module
public import SharpSparseBases.AlgorithmMachineGridChosenProjectionTape
public import SharpSparseBases.AlgorithmMachineGridPreparedRearm
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridChosenProvision
open Turing ConditionalTM2 StackLinker CountedStackCompiler
/-- Retire local owners by actual pops. The enclosing generator may choose
which physical banks are external aliases and hence must not be cleared. -/
theorem rearm_after {d a:ℕ} (ha:0<a) (keep:Bank d a→Bool)
    (x y:TM2.Cfg (Alphabet (d:=d) (a:=a)) (Phase d a) (Option Bool))
    (t L:ℕ) (h:Ticks (TM2.step (machine d a ha)) t x y) (hL:Bounded x.stk L):
    let slots:=FiniteDrain.scratchSlots keep
    ∃ n≤Fintype.card (Bank d a)*(L+5*t+1)+1,∃ z,
      Ticks (TM2.step (FiniteDrain.machine slots)) n
        (FiniteDrain.cfg (some (FiniteDrain.start (Fintype.card (FiniteDrain.Scratch keep)))) y.var y.stk) z ∧
      z.l=none ∧ z.var=none ∧ ∀ k,z.stk k=if keep k then y.stk k else []:=by
  obtain ⟨n,hn,z,hz,hl,hv,hk⟩:=FiniteDrain.actual_clear_after keep (machine d a ha) x y t L 5 h hL (stack_calls d a ha)
  exact ⟨n,by simpa [Nat.mul_comm 5 t] using hn,z,hz,hl,hv,hk⟩
noncomputable def keepSource {d a:ℕ} (k:Bank d a):Bool:=
  decide ((∃ i,k=.inl (radial i)) ∨ k=.inl dense ∨ k=.inr (.prep .incidence))
theorem rearm_source_words {d a:ℕ} (s z:Bank d a→List Bool)
    (h:∀k,z k=if keepSource k then s k else []):
    (∀ i,z (.inl (radial i))=s (.inl (radial i))) ∧
    z (.inl dense)=s (.inl dense) ∧
    z (.inr (.prep .incidence))=s (.inr (.prep .incidence)) ∧
    (∀i,z (.inl (rank i))=[]) ∧ z (iOwner d a)=[] ∧ z (yOwner d a)=[] ∧ z (mOwner d a)=[]:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i;rw [h];simp [keepSource]
  · rw [h];simp [keepSource]
  · rw [h];simp [keepSource]
  · intro i;rw [h];simp [keepSource,rank,radial,dense]
  · rw [h];simp [keepSource,iOwner]
  · rw [h];simp [keepSource,yOwner]
  · rw [h];simp [keepSource,mOwner]
end SharpSparseBases.Algorithm.Binary.GridChosenProvision
