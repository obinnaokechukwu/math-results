module
public import SharpSparseBases.AlgorithmMachineDenseRowRead
public import SharpSparseBases.AlgorithmMachineWeightedMask

/-! Actual original dense I[x,y] and I[x,c,y] row-major incidence
tables; a selected source row is physically extracted, not supplied
as descriptor-specific mask data. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DenseRowRead
open Turing ConditionalTM2 CountedStackCompiler
open WeightedGreedy

def rowBits {N : ℕ} (I : Finset (Fin N)) : List Bool:=List.ofFn fun y=>decide (y∈I)
def dense {R N : ℕ} (I : Fin R→Finset (Fin N)) : List Bool:=
  (List.ofFn fun x=>rowBits (I x)).flatten
def marked {R C N : ℕ} (I : Fin R→Finset (Fin N)) (marks : Fin R→Fin N→Finset (Fin C)) :
    Fin (R*C)→Finset (Fin N) :=
  fun z=>let p:=(finProdFinEquiv : Fin R × Fin C ≃ Fin (R*C)).symm z
         markColumns (I p.1) (marks p.1) p.2
def markedDense {R C N : ℕ} (I : Fin R→Finset (Fin N)) (marks : Fin R→Fin N→Finset (Fin C)) : List Bool:=
  dense (marked I marks)
theorem row_length {N : ℕ} (I : Finset (Fin N)) : (rowBits I).length=N:=by simp [rowBits]
private theorem flatten_length_const (xs : List (List Bool)) (N : ℕ) (h : ∀ x∈xs,x.length=N) :
    xs.flatten.length=xs.length*N := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have h₁:=h x (by simp)
    have h₂:=ih (fun y hy=>h y (by simp [hy]))
    simp [List.flatten_cons,h₁,h₂,Nat.add_mul,Nat.add_comm]
theorem dense_split {R N : ℕ} (I : Fin R→Finset (Fin N)) (x : Fin R) :
    ∃ pre tail,pre.length=x.val*N ∧ dense I=pre++rowBits (I x)++tail := by
  let xs:=List.ofFn fun x=>rowBits (I x)
  have hx : x.val<xs.length:=by simp [xs]
  let pre:=(xs.take x.val).flatten
  let tail:=(xs.drop (x.val+1)).flatten
  have hpre : pre.length=x.val*N:=by
    unfold pre
    rw [flatten_length_const _ N]
    · simp [xs]
    · intro y hy
      have hh:=List.mem_ofFn.mp (List.mem_of_mem_take hy : y∈List.ofFn fun x=>rowBits (I x))
      obtain ⟨j,rfl⟩:=hh;exact row_length _
  have hxs : xs=xs.take x.val++xs[x.val]::xs.drop (x.val+1):=by rw [←List.drop_eq_getElem_cons hx];exact (List.take_append_drop _ _).symm
  have hval : xs[x.val]=rowBits (I x):=by simp [xs]
  refine ⟨pre,tail,hpre,?_⟩
  unfold dense pre tail
  change xs.flatten=_
  conv_lhs=>rw [hxs]
  simp [List.flatten_append,hval,List.append_assoc]

theorem encoded_source_row {R N : ℕ} (I : Fin R→Finset (Fin N)) (x : Fin R) :
    Ticks (TM2.step machine) (2*x.val+3+(x.val*(2*N+3)+4)+(2*N+3)+(2*(x.val*N)+3*N+5)+1)
      (input x.val N (dense I)) (output x.val N (dense I) (rowBits (I x))) := by
  obtain ⟨pre,tail,hp,he⟩:=dense_split I x
  have h:=encoded x.val N pre (rowBits (I x)) tail hp (row_length _)
  rw [hp,row_length,←he] at h
  exact h

theorem encoded_mark_row {R C N : ℕ} (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x : Fin R) (c : Fin C) :
    let z:=(finProdFinEquiv : Fin R × Fin C ≃ Fin (R*C)) (x,c)
    Ticks (TM2.step machine) (2*z.val+3+(z.val*(2*N+3)+4)+(2*N+3)+(2*(z.val*N)+3*N+5)+1)
      (input z.val N (markedDense I marks)) (output z.val N (markedDense I marks) (rowBits (markColumns (I x) (marks x) c))) := by
  dsimp
  have h:=encoded_source_row (marked I marks) ((finProdFinEquiv : Fin R × Fin C ≃ Fin (R*C)) (x,c))
  simpa [markedDense,marked] using h

end SharpSparseBases.Algorithm.Binary.DenseRowRead
