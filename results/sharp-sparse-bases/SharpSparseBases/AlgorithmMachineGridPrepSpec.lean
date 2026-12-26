module
public import SharpSparseBases.AlgorithmMachineGridMasterInitBank
public import SharpSparseBases.AlgorithmMachineGridMasterInitRadix
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridPrep
open GridSourceMaster GridSharedScore GridDynamicOwners GridInitCommand
abbrev Host (d a:ℕ):=GridSlotsLoop.Bank d a
abbrev Index (d a:ℕ):=Fin d⊕(Component⊕(Σ i:Fin (d+2),RawTarget (stageM d a i)))
noncomputable instance indexFinite (d a:ℕ):Fintype (Index d a):=by unfold Index RawTarget;infer_instance
def sh {d a:ℕ} (k:Shared d):Host d a:=.inl (.inl (.inl (.inl k)))
def loc {d a:ℕ} (i:Fin (d+2)) (k:Banks d a i):Host d a:=.inl (.inl (.inl (.inr ⟨i,k⟩)))
def count {d a:ℕ} (i:Fin d):Host d a:=.inr (.count i)
def radixOwner {d a:ℕ}:InputRad d→Host d a
  | .row=>sh (.radix 0)
  | .last=>sh (.radix (Fin.last (d+1)))
  | .count i=>count i
def source {d a:ℕ}:Index d a→Host d a
  | .inl i=>count i
  | .inr (.inl .den)=>sh .one
  | .inr (.inl _)=>sh .zero
  | .inr (.inr ⟨_,.inl _⟩)=>sh .zero
  | .inr (.inr ⟨i,.inr j⟩)=>radixOwner (stageInput d a i j)
def dest {d a:ℕ}:Index d a→Host d a
  | .inl i=>sh (.support i)
  | .inr (.inl c)=>sh (.ledger false c)
  | .inr (.inr ⟨i,j⟩)=>loc i (embedLocal i (rawTarget j))
def kind {d a:ℕ}:Index d a→Kind
  | .inl _=>.full
  | .inr (.inl _)=>.copy
  | .inr (.inr ⟨_,.inl _⟩)=>.copy
  | .inr (.inr ⟨_,.inr _⟩)=>.tail
theorem dest_ne_radix {d a:ℕ} (i:Index d a) (r:InputRad d):dest i≠radixOwner r:=by
  cases i with
  | inl i=>cases r <;> simp [dest,radixOwner,sh,count]
  | inr i=>cases i with
    | inl i=>cases r <;> simp [dest,radixOwner,sh,count]
    | inr i=>cases r <;> simp [dest,radixOwner,loc,sh,count]
theorem dest_ne_zero {d a:ℕ} (i:Index d a):dest i≠sh .zero:=by
  cases i with
  | inl i=>simp [dest,sh]
  | inr i=>cases i <;> simp [dest,sh,loc]
theorem dest_ne_one {d a:ℕ} (i:Index d a):dest i≠sh .one:=by
  cases i with
  | inl i=>simp [dest,sh]
  | inr i=>cases i <;> simp [dest,sh,loc]
theorem dest_ne_source {d a:ℕ} (i j:Index d a):dest i≠source j:=by
  cases j with
  | inl j=>exact dest_ne_radix i (.count j)
  | inr j=>cases j with
    | inl j=>cases j <;> first | exact dest_ne_one i | exact dest_ne_zero i
    | inr j=>rcases j with ⟨j,k⟩;cases k with
      | inl p=>exact dest_ne_zero i
      | inr k=>exact dest_ne_radix i (stageInput d a j k)
theorem dest_inj {d a:ℕ}:Function.Injective (@dest d a):=by
  intro i j h
  cases i with
  | inl i=>cases j with
    | inl j=>simp [dest,sh] at h;exact congrArg Sum.inl h
    | inr j=>cases j <;> simp [dest,sh,loc] at h
  | inr i=>cases i with
    | inl i=>cases j with
      | inl j=>simp [dest,sh] at h
      | inr j=>cases j with
        | inl j=>simp [dest,sh] at h;subst j;rfl
        | inr j=>simp [dest,sh,loc] at h
    | inr i=>cases j with
      | inl j=>simp [dest,sh,loc] at h
      | inr j=>cases j with
        | inl j=>simp [dest,sh,loc] at h
        | inr j=>
          rcases i with ⟨i,k⟩;rcases j with ⟨j,l⟩
          change loc i (embedLocal i (rawTarget k))=loc j (embedLocal j (rawTarget l)) at h
          simp only [loc,Sum.inl.injEq,Sum.inr.injEq,Sigma.mk.inj_iff] at h
          obtain ⟨rfl,h⟩:=h
          have e:=eq_of_heq h
          have e':rawTarget k=rawTarget l:=Option.some.inj (by simpa only [classify_embed] using congrArg (classifyLocal i) e)
          have :=rawTarget_inj e';subst l;rfl
def command {d a:ℕ} (i:Index d a):Command (Host d a):=
  ⟨source i,dest i,(dest_ne_source i i).symm,kind i⟩
noncomputable def indexOrder (d a:ℕ):Fin (Fintype.card (Index d a))≃Index d a:=(Fintype.equivFin _).symm
noncomputable def commands (d a:ℕ):Fin (Fintype.card (Index d a))→Command (Host d a):=
  command ∘ indexOrder d a
end SharpSparseBases.Algorithm.Binary.GridPrep
