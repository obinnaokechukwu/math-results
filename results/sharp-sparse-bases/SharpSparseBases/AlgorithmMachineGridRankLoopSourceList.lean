module
public import SharpSparseBases.AlgorithmMachineGridCandidateComplete
public import SharpSparseBases.AlgorithmMachineRawArgmaxMeaning
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRankLoop
open GridJobs GridOnline GridCandidateMaster GridSupportLookup RawArgmax
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
def zAt (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (i:Fin d) (j:Fin (b i))
    (h:S ⟨i,j⟩=Finset.univ) (r:Fin (sizes i)):↥(S ⟨i,j⟩):=
  ⟨(alphabet i).symm r,by rw [h];exact Finset.mem_univ _⟩
omit [∀i,DecidableEq (Z i)] in
theorem zAt_rank (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (i:Fin d) (j:Fin (b i))
    (h:S ⟨i,j⟩=Finset.univ) (r:Fin (sizes i)):
    (alphabet i (zAt S alphabet i j h r).val).val=r.val:=by simp [zAt]
def rankList (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (i:Fin d) (j:Fin (b i))
    (h:S ⟨i,j⟩=Finset.univ):List ↥(S ⟨i,j⟩):=List.ofFn (zAt S alphabet i j h)
theorem supported_full_list {I:Type} {A:I→Type} [∀i,Fintype (A i)] [∀i,DecidableEq (A i)] (i:I) (T:Finset (A i)) (h:T=Finset.univ) (xs:List (A i)):
    supportedList (i:=i) T xs=xs.map (fun x:A i=>(⟨x,by rw [h];exact Finset.mem_univ x⟩ : ↥T)) :=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have hx:x∈T:=by rw [h];exact Finset.mem_univ _
    simp [supportedList,hx,←ih]
theorem rankList_source (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (i:Fin d) (j:Fin (b i))
    (h:S ⟨i,j⟩=Finset.univ):
    supportedList (I:=GridSlot b) (α:=fun s=>Z s.1) (i:=⟨i,j⟩) (S ⟨i,j⟩) (List.ofFn (alphabet i).symm)=rankList S alphabet i j h:=by
  rw [supported_full_list (A:=fun s:GridSlot b=>Z s.1) ⟨i,j⟩ (S ⟨i,j⟩) h (List.ofFn (alphabet i).symm),List.map_ofFn]
  rfl
omit [∀i,Fintype (Z i)] in
theorem nextBest_prefix (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (S:GridSupports Z b) (base:SupportAssignment S) (i:Fin d) (j:Fin (b i))
    (z:↥(S ⟨i,j⟩)) (best:Option ↥(S ⟨i,j⟩)):
    some (nextBest L F S base i j z best)=RawArgmax.prefixBest (sourceScore L F S base i j) best z:=by
  cases best <;> rfl
noncomputable def bestBefore (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (i:Fin d) (j:Fin (b i)) (h:S ⟨i,j⟩=Finset.univ) (k:ℕ):Option ↥(S ⟨i,j⟩):=
  ((rankList S alphabet i j h).take k).foldl (RawArgmax.prefixBest (sourceScore L F S base i j)) none
theorem bestBefore_next (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (i:Fin d) (j:Fin (b i)) (h:S ⟨i,j⟩=Finset.univ) (k:Fin (sizes i)):
    bestBefore L F S alphabet base i j h (k.val+1)=
      some (nextBest L F S base i j (zAt S alphabet i j h k) (bestBefore L F S alphabet base i j h k.val)):=by
  unfold bestBefore
  rw [List.take_succ_eq_append_getElem (by simp [rankList]),List.foldl_append]
  simp only [List.foldl_cons,List.foldl_nil,nextBest_prefix,rankList,List.getElem_ofFn]
theorem bestBefore_some (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (i:Fin d) (j:Fin (b i)) (h:S ⟨i,j⟩=Finset.univ) (k:ℕ) (hk:0<k) (hkn:k≤sizes i):
    (bestBefore L F S alphabet base i j h k).isNone=false:=by
  have e:k-1+1=k:=by omega
  rw [←e]
  exact congrArg Option.isNone (bestBefore_next L F S alphabet base i j h ⟨k-1,by omega⟩)
theorem best_final (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (i:Fin d) (j:Fin (b i)) (h:S ⟨i,j⟩=Finset.univ):
    bestBefore L F S alphabet base i j h (sizes i)=
      chooseCoordinate (fun s:GridSlot b=>List.ofFn (alphabet s.1).symm)
        (fun S base=>gridEvaluate F S base a L.B L.RT) S ⟨i,j⟩ base:=by
  unfold bestBefore chooseCoordinate
  rw [List.take_of_length_le (by simp [rankList]),RawArgmax.fold_argmax]
  change combineBest (sourceScore L F S base i j) none (argmax (sourceScore L F S base i j) (rankList S alphabet i j h))=argmax (sourceScore L F S base i j) (supportedList (I:=GridSlot b) (α:=fun s=>Z s.1) (i:=⟨i,j⟩) (S ⟨i,j⟩) (List.ofFn (alphabet i).symm))
  rw [rankList_source]
  rfl
end SharpSparseBases.Algorithm.Binary.GridRankLoop
