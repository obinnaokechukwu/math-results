module
public import SharpSparseBases.AlgorithmMachineCompactIngressWidth
public import SharpSparseBases.AlgorithmMachineRawRationalReady
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactIngress
open SharpSparseBases.Algorithm
def values {d:ℕ} (N m:ℕ) (sizes:Fin (d+2)→ℕ) (fr:Fin (d+2)→Fraction):Fin (3*(d+2)+2)→ℕ:=fun j=>
  if j.val=0 then N else if j.val=1 then m
  else if hj:j.val<d+2+2 then sizes ⟨j.val-2,by omega⟩
  else if hk:j.val<2*(d+2)+2 then (fr ⟨j.val-(d+2+2),by omega⟩).numerator.toNat
  else (fr ⟨j.val-(2*(d+2)+2),by omega⟩).denominator

def header {d:ℕ} (N m:ℕ) (sizes:Fin (d+2)→ℕ) (fr:Fin (d+2)→Fraction):Fin (3*(d+2)+2)→List Bool:=
  fun i=>RawPadding.compactWord (values N m sizes fr i)
theorem padded_header {d:ℕ} (w N m:ℕ) (sizes:Fin (d+2)→ℕ) (fr:Fin (d+2)→Fraction):
    RawRationalReady.headerFields w N m sizes fr=fun i=>bits w (values N m sizes fr i):=by
  funext i
  unfold RawRationalReady.headerFields values
  simp only [RawRationalReady.h]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl
theorem values_list {d:ℕ} (N m:ℕ) (sizes:Fin (d+2)→ℕ) (fr:Fin (d+2)→Fraction):
    List.ofFn (values N m sizes fr)=List.ofFn (RawPadding.rawValues N m sizes)++AxisCompactWidth.rawNumbers fr:=by
  unfold AxisCompactWidth.rawNumbers
  apply List.ext_getElem
  · simp;omega
  · intro i hi hj
    rw [List.getElem_ofFn]
    simp only [List.length_ofFn] at hi
    by_cases h0:i<d+2+2
    · rw [List.getElem_append_left (by simp only [List.length_ofFn];omega)]
      rw [List.getElem_ofFn]
      change values N m sizes fr ⟨i,hi⟩=RawPadding.rawValues N m sizes ⟨i,by omega⟩
      unfold values RawPadding.rawValues
      by_cases e0:i=0
      · subst i;rfl
      · by_cases e1:i=1
        · subst i;rfl
        · obtain ⟨q,rfl⟩ : ∃ q:ℕ,i=q+1+1:=⟨i-2,by omega⟩
          change (if q+1+1=0 then N else if q+1+1=1 then m else if hj:q+1+1<d+2+2 then sizes ⟨q+1+1-2,by omega⟩ else _) = sizes ⟨q,by omega⟩
          rw [ite_eq_right e0,ite_eq_right e1,dite_eq_left h0];rfl
    · rw [List.getElem_append_right (by simp only [List.length_ofFn];omega)]
      simp only [List.length_ofFn]
      by_cases h1:i-(d+2+2)<d+2
      · rw [List.getElem_append_left (by simp only [List.length_ofFn];omega)]
        rw [List.getElem_ofFn]
        change values N m sizes fr ⟨i,hi⟩=_
        unfold values
        have hz:i≠0:=by omega
        have ho:i≠1:=by omega
        have e:i<2*(d+2)+2:=by omega
        simp [hz,ho,h0,e]
      · rw [List.getElem_append_right (by simp only [List.length_ofFn];omega)]
        simp only [List.length_ofFn]
        rw [List.getElem_ofFn]
        change values N m sizes fr ⟨i,hi⟩=_
        unfold values
        have hz:i≠0:=by omega
        have ho:i≠1:=by omega
        have e:¬i<2*(d+2)+2:=by omega
        simp only [hz,ho,h0,e,ite_false,dite_false]
        congr 2
        apply Fin.ext;dsimp;omega

def compactInput {d:ℕ} (N:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction):List Bool:=
  RawHeader.wireFrom (header N qs.length sizes fr) 0++SparseRepresentatives.inputWire (RawPadding.compactRequests qs)
theorem compactInput_length {d:ℕ} (N:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction):
    (compactInput N sizes qs fr).length=AxisCompactWidth.augmentedSize N qs.length sizes qs fr:=by
  unfold compactInput AxisCompactWidth.augmentedSize RawPadding.compactSize AxisCompactWidth.costWire
    RawHeader.wireFrom RawHeader.pending header RawPadding.compactHeader
  simp only [List.drop_zero,List.length_append]
  have he:List.ofFn (fun i=>RawPadding.compactWord (values N qs.length sizes fr i))=
      (List.ofFn (values N qs.length sizes fr)).map RawPadding.compactWord:=by simp [List.map_ofFn,Function.comp_def]
  rw [he,values_list,List.map_append,List.flatMap_append,List.length_append]
  have hh:List.ofFn (fun i=>RawPadding.compactWord (RawPadding.rawValues N qs.length sizes i))=
      (List.ofFn (RawPadding.rawValues N qs.length sizes)).map RawPadding.compactWord:=by simp [List.map_ofFn,Function.comp_def]
  rw [hh];omega
end SharpSparseBases.Algorithm.Binary.CompactIngress
