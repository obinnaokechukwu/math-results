module
public import SharpSparseBases.AlgorithmMachineTwoDirectSingleton
public import SharpSparseBases.AlgorithmMachineTwoSampleRowSource
public import SharpSparseBases.AlgorithmMachineTwoColumnSource

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectSingleton
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
set_option linter.unusedSimpArgs false
theorem finish (zero row out:List Bool):
    Ticks (TM2.step machine) 2 (cfg (some .head) none [false] zero [] row [] out)
      (cfg none (some false) [] zero [] row [] out):=by
  have h:TM2.step machine (cfg (some .head) none [false] zero [] row [] out)=
      some (cfg (some .done) (some false) [] zero [] row [] out):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update];funext j;cases j <;> rfl
  exact ticks_join (ticks_one h) (ticks_one rfl)

def payload (row zero:List Bool) (j:ℕ):List Bool:=row++zero.set j true
theorem fold_record (xs:List ℕ) (row zero out:List Bool):
    xs.foldl (fun acc j=>record row zero j++acc) out=
      xs.reverse.flatMap (record row zero)++out:=by
  induction xs generalizing out with
  | nil=>rfl
  | cons j xs ih=>simp [List.foldl_cons,ih,List.reverse_cons,List.flatMap_append,List.append_assoc]
theorem all (xs:List ℕ) (zero row out:List Bool) (h:∀ j∈xs,j<zero.length):
    ∃ n≤xs.length*(4*zero.length+3*zero.length+5*(row.length+zero.length)+23)+2,
      Ticks (TM2.step machine) n
        (cfg (some .head) none (PrefixRankAppend.wire xs) zero [] row [] out)
        (cfg none (some false) [] zero [] row [] (xs.reverse.flatMap (record row zero)++out)):=by
  have hrun:∃ n≤xs.length*(4*zero.length+3*zero.length+5*(row.length+zero.length)+23)+2,
      Ticks (TM2.step machine) n
        (cfg (some .head) none (PrefixRankAppend.wire xs) zero [] row [] out)
        (cfg none (some false) [] zero [] row [] (xs.foldl (fun acc j=>record row zero j++acc) out)):=by
    induction xs generalizing out with
    | nil=>exact ⟨2,by simp,by simpa [PrefixRankAppend.wire] using finish zero row out⟩
    | cons j xs ih=>
      have hj:=h j (by simp)
      have h1:=one j (PrefixRankAppend.wire xs) zero row out hj
      obtain ⟨n,hn,h2⟩:=ih (record row zero j++out) (fun y hy=>h y (by simp [hy]))
      refine ⟨4*j+3*zero.length+5*(row.length+zero.length)+23+n,?_,?_⟩
      · simp only [List.length_cons,Nat.add_mul,Nat.one_mul];omega
      · simpa [PrefixRankAppend.wire,List.flatMap_cons,List.append_assoc,List.foldl_cons] using ticks_join h1 h2
  rw [fold_record] at hrun
  exact hrun
theorem queue_records (xs:List ℕ) (row zero:List Bool):
    xs.flatMap (record row zero)++[false]=TrialList.queueWire (xs.map (payload row zero)):=by
  induction xs with
  | nil=>rfl
  | cons j xs ih=>simp [record,payload,TrialList.queueWire,List.append_assoc,ih]
variable {N R r:ℕ}
theorem zero_onehot (j:Fin N):(List.replicate N false).set j.val true=Bitmap.mask ({j}:Finset (Fin N)):=by
  apply List.ext_getElem
  · simp [Bitmap.mask]
  · intro i hi hj
    by_cases he:i=j.val
    · subst i;simp [List.getElem_set,Bitmap.mask]
    · simp [List.getElem_set,Bitmap.mask,he,Ne.symm he,Fin.ext_iff]
theorem source_payload (T:TwoTable R r N) (x:Fin R):
    (List.ofFn fun a:Fin r=>(T.F x a emptyMiddle).val).map
      (payload (Bitmap.mask ({x}:Finset (Fin R))) (List.replicate N false))=
      (directSingleTrials T x).map (fun tr=>Bitmap.mask tr.box.rows++Bitmap.mask tr.box.last):=by
  unfold directSingleTrials
  simp only [List.map_ofFn,Function.comp_def]
  congr 1
  funext a
  simp [payload,twoBox,zero_onehot]
theorem encoded_source (T:TwoTable R r N) (x:Fin R):
    let xs:=List.ofFn fun a:Fin r=>(T.F x a emptyMiddle).val
    let row:=Bitmap.mask ({x}:Finset (Fin R))
    let zero:=List.replicate N false
    ∃ n≤r*(7*N+5*(R+N)+23)+2,Ticks (TM2.step machine) n
      (cfg (some .head) none (PrefixRankAppend.wire xs) zero [] row [] [false])
      (cfg none (some false) [] zero [] row [] (TrialList.queueWire ((directSingleTrials T x).reverse.map
          (fun tr=>Bitmap.mask tr.box.rows++Bitmap.mask tr.box.last)))):=by
  intro xs row zero
  have hx:∀ j∈xs,j<zero.length:=by
    intro j hj;obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hj;simp [zero]
  obtain ⟨n,hn,h⟩:=all xs zero row [false] hx
  rw [queue_records,List.map_reverse,show xs.map (payload row zero)=(directSingleTrials T x).map _ from source_payload T x,←List.map_reverse] at h
  refine ⟨n,hn.trans ?_,h⟩
  simp [xs,row,zero,Bitmap.mask_length]
  ring_nf
  exact le_rfl
end SharpSparseBases.Algorithm.Binary.TwoDirectSingleton
