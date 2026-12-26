module
public import SharpSparseBases.AlgorithmMachineSparseFallback
import Mathlib.Tactic

/-! Meaning of the binary sparse output. A representative list is a sparse
encoding of the coordinate-wise union, not a dense full-alphabet bitmap. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SparseFallback
open Turing
open ConditionalTM2 (Ticks)
variable {h:ℕ}

abbrev Tuple := Fin h→ℕ
def encodeTuple (w:ℕ) (p:Tuple (h:=h)):SparseRepresentatives.Cell:=List.ofFn fun i=>bits w (p i)
def encodeRequests (w:ℕ) (rs:List (List (Tuple (h:=h)))):List SparseRepresentatives.Request:=
  rs.map fun a=>a.map (encodeTuple w)
def representatives (rs:List (List (Tuple (h:=h)))):List (Tuple (h:=h)):=rs.filterMap List.head?

noncomputable def sparseBox (rs:List (List (Tuple (h:=h)))) (i:Fin h):Finset ℕ:=
  ((representatives rs).map fun p=>p i).toFinset

theorem reps_encoding (w:ℕ) (rs:List (List (Tuple (h:=h)))) :
    SparseRepresentatives.reps (encodeRequests w rs)=(representatives rs).map (encodeTuple w):=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    cases r <;> simp [encodeRequests,SparseRepresentatives.reps,representatives,List.filterMap_cons,List.head?] at * <;> exact ih

theorem representatives_count (rs:List (List (Tuple (h:=h)))):(representatives rs).length≤rs.length:=by
  unfold representatives
  exact List.length_filterMap_le ..

theorem representative_mem (rs:List (List (Tuple (h:=h)))) (r:List (Tuple (h:=h))) (hr:r∈rs) (hn:r≠[]):
    ∃ p∈r,p∈representatives rs:=by
  cases r with
  | nil=>contradiction
  | cons p ps=>
    refine ⟨p,by simp,?_⟩
    exact List.mem_filterMap.mpr ⟨p::ps,hr,rfl⟩

theorem sparseBox_covers (rs:List (List (Tuple (h:=h)))) (r:List (Tuple (h:=h))) (hr:r∈rs) (hn:r≠[]):
    ∃ p∈r,∀ i,p i∈sparseBox rs i:=by
  obtain ⟨p,hp,hm⟩:=representative_mem rs r hr hn
  exact ⟨p,hp,fun i=>List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hm,rfl⟩)⟩

theorem sparseBox_size (rs:List (List (Tuple (h:=h)))):∑ i:Fin h,(sparseBox rs i).card≤h*rs.length:=by
  have hcard:=representatives_count rs
  calc
    _≤∑ _i:Fin h,rs.length:=Finset.sum_le_sum (fun i _=>by
      unfold sparseBox
      exact (List.toFinset_card_le _).trans (by simpa using hcard))
    _=h*rs.length:=by simp

theorem representatives_subset (rs:List (List (Tuple (h:=h)))) (p:Tuple (h:=h))
    (hp:p∈representatives rs):∃ r∈rs,p∈r := by
  obtain ⟨r,hr,hhead⟩:=List.mem_filterMap.mp hp
  cases r with
  | nil=>simp at hhead
  | cons a as=>have he:a=p:=Option.some.inj hhead;subst a;exact ⟨p::as,hr,by simp⟩

theorem encodeTuple_read (w:ℕ) (p:Tuple (h:=h)) (hp:∀i,p i<2^w):
    (encodeTuple w p).map value=List.ofFn p:=by
  rw [encodeTuple,List.map_ofFn]
  congr 1
  funext i
  exact value_bits (hp i)

theorem encoded_large_sparse (N w:ℕ) (hh:0<h) (rs:List (List (Tuple (h:=h))))
    (hm:0<rs.length) (H:rs.length^(2*h)<N) (hn:∀ r∈rs,r≠[])
    (hfit:∀r∈rs,∀p∈r,∀i,p i<2^w) :
    let raw:=encodeRequests w rs
    let u:=width h N raw.length
    ∃ t≤clock u h raw,
      Ticks (TM2.step machine) t (input u h N raw.length raw)
        (final true u h N raw.length raw) ∧
      (final true u h N raw.length raw).stk (.reps .output)=
        SparseRepresentatives.requestWire ((representatives rs).map (encodeTuple w)) ∧
      (∀ p∈representatives rs,(encodeTuple w p).map value=List.ofFn p) ∧
      (∀ r∈rs,∃ p∈r,∀i,p i∈sparseBox rs i) ∧
      ∑ i:Fin h,(sparseBox rs i).card≤h*rs.length:=by
  dsimp only
  have hm':0<(encodeRequests w rs).length:=by simpa [encodeRequests] using hm
  have H':(encodeRequests w rs).length^(2*h)<N:=by simpa [encodeRequests] using H
  obtain ⟨t,ht,hT⟩:=encoded_size_only h N hh (encodeRequests w rs) hm'
  rw [decide_eq_true H'] at hT
  refine ⟨t,ht,hT,by change SparseRepresentatives.requestWire (SparseRepresentatives.reps (encodeRequests w rs))=_;rw [reps_encoding],
    ?_,fun r hr=>sparseBox_covers rs r hr (hn r hr),sparseBox_size rs⟩
  intro p hp
  obtain ⟨r,hr,hpr⟩:=representatives_subset rs p hp
  exact encodeTuple_read w p (hfit r hr p hpr)

end SharpSparseBases.Algorithm.Binary.SparseFallback
