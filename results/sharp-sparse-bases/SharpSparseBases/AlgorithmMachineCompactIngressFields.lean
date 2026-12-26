module
public import SharpSparseBases.AlgorithmMachineCompactIngressSource
public import SharpSparseBases.AlgorithmMachinePadWord
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactIngress
open SharpSparseBases.Algorithm
theorem member_length_flatMap {α:Type} (f:α→List Bool) (xs:List α) (a:α) (ha:a∈xs):
    (f a).length≤(xs.flatMap f).length:=by
  induction xs with
  | nil=>simp at ha
  | cons x xs ih=>
    simp only [List.mem_cons] at ha
    simp only [List.flatMap_cons,List.length_append]
    rcases ha with rfl|ha
    · omega
    · have hh:=ih ha;omega
theorem bitField_length_le (xs:List Bool):xs.length≤(CoeffLoad.bitField xs).length:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [CoeffLoad.bitField];omega
theorem source_field_bound (rs:List SparseRepresentatives.Request) (r:SparseRepresentatives.Request) (hr:r∈rs)
    (c:SparseRepresentatives.Cell) (hc:c∈r) (x:List Bool) (hx:x∈c):
    x.length≤(SparseRepresentatives.inputWire rs).length:=by
  have h1:=member_length_flatMap (fun x=>true::CoeffLoad.bitField x) c x hx
  have h2:=member_length_flatMap (fun c=>true::SparseRepresentatives.cellWire c) r c hc
  have h3:=member_length_flatMap (fun r=>true::SparseRepresentatives.requestWire r) rs r hr
  have h4:=bitField_length_le x
  simp only [List.length_cons] at h1 h2 h3
  simp only [SparseRepresentatives.cellWire,SparseRepresentatives.requestWire,SparseRepresentatives.inputWire,List.length_append,List.length_singleton] at h2 h3 ⊢
  omega
theorem header_field_bound {K:ℕ} (xs:Fin K→List Bool) (i:Fin K):
    (xs i).length≤(RawHeader.wireFrom xs 0).length:=by
  have h:=member_length_flatMap FieldParse.wire (List.ofFn xs) (xs i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  unfold RawHeader.wireFrom RawHeader.pending
  simp only [List.drop_zero]
  unfold FieldParse.wire at h ⊢
  simp only [List.length_append,List.length_replicate,List.length_cons] at h
  omega
theorem width_ge_size (h S:ℕ):S≤2*RawArithmeticBudget.P_common h S+1:=by
  unfold RawArithmeticBudget.P_common RawArithmeticBudget.baseBudget
  omega
theorem source_header_fit {d:ℕ} (N:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction)
    (i:Fin (3*(d+2)+2)):
    (header N qs.length sizes fr i).length≤2*RawArithmeticBudget.weightedWidth N sizes qs fr+1:=by
  rw [weightedWidth_eq]
  have h:=header_field_bound (header N qs.length sizes fr) i
  have hs:(RawHeader.wireFrom (header N qs.length sizes fr) 0).length≤(compactInput N sizes qs fr).length:=by simp [compactInput]
  rw [compactInput_length] at hs
  exact h.trans (hs.trans (width_ge_size _ _))
theorem source_incidence_fit {d:ℕ} (N:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction)
    (r:SparseRepresentatives.Request) (hr:r∈RawPadding.compactRequests qs)
    (c:SparseRepresentatives.Cell) (hc:c∈r) (x:List Bool) (hx:x∈c):
    x.length≤2*RawArithmeticBudget.weightedWidth N sizes qs fr+1:=by
  rw [weightedWidth_eq]
  have h:=source_field_bound _ r hr c hc x hx
  have hs:(SparseRepresentatives.inputWire (RawPadding.compactRequests qs)).length≤(compactInput N sizes qs fr).length:=by simp [compactInput]
  rw [compactInput_length] at hs
  exact h.trans (hs.trans (width_ge_size _ _))
theorem pad_compactWord (w x:ℕ) (h:(RawPadding.compactWord x).length≤w):
    RawPadding.compactWord x++List.replicate (w-(RawPadding.compactWord x).length) false=bits w x:=by
  rw [RawPadding.compactWord_length] at h ⊢
  unfold RawPadding.compactWord
  have he:Nat.log 2 x+1+(w-(Nat.log 2 x+1))=w:=by omega
  rw [←PadWord.bits_pad _ _ _ (Nat.lt_pow_succ_log_self (b:=2) (by decide) x),he]
end SharpSparseBases.Algorithm.Binary.CompactIngress
