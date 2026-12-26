module
public import SharpSparseBases.AlgorithmMachineAxisCompactWidth
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AxisCompactWidth
open SharpSparseBases.Algorithm

theorem compact_requests_le (qs:List Recount.Request):
    qs.length≤(SparseRepresentatives.inputWire (RawPadding.compactRequests qs)).length:=by
  induction qs with
  | nil=>simp [RawPadding.compactRequests,SparseRepresentatives.inputWire]
  | cons q qs ih=>
    simp [RawPadding.compactRequests,SparseRepresentatives.inputWire,List.length_flatMap] at *
    omega

theorem small_guard_bound {h d:ℕ} (N:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction)
    (hsmall:N≤qs.length^(2*h)) (hs:∀i,sizes i≤N) (hm:qs.length≤N):
    let S:=augmentedSize N qs.length sizes qs fr
    let P:=S^(2*h)
    N≤P ∧ qs.length≤P ∧ ∀i,sizes i≤P:=by
  intro S P
  have hS:qs.length≤S:=by
    have hlen:=compact_requests_le qs
    unfold S augmentedSize RawPadding.compactSize
    omega
  have hN:N≤P:=hsmall.trans (Nat.pow_le_pow_left hS _)
  exact ⟨hN,hm.trans hN,fun i=>(hs i).trans hN⟩

def recommendedWidth (h d S:ℕ):ℕ:=pivotWidth d S (S^(2*h))
def weightedWidth {h d:ℕ} (N:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction):ℕ:=
  RawPadding.chooseWidth (fun _=>recommendedWidth h d (augmentedSize N qs.length sizes qs fr)) N qs.length sizes qs

theorem weighted_width_bound {h d:ℕ} (N:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction):
    let S:=augmentedSize N qs.length sizes qs fr
    weightedWidth N sizes qs fr≤recommendedWidth h d S+(2*h+4)*S+h+3:=by
  intro S
  have H:=RawPadding.chooseWidth_bound (fun _=>recommendedWidth h d S) N qs.length sizes qs
  have hS:RawPadding.compactSize N qs.length sizes qs≤S:=by unfold S augmentedSize;omega
  exact H.trans (by
    have hn:=Nat.mul_le_mul_left (2*h+4) hS
    omega)

theorem weighted_padding_bound {h d:ℕ} (N:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction):
    let S:=augmentedSize N qs.length sizes qs fr
    let w:=weightedWidth N sizes qs fr
    RawSmallPrep.size w N qs.length sizes (SparseExpand.encodeBinary w qs)+
      (((rawNumbers fr).map (bits w)).flatMap FieldParse.wire).length≤
      (2*(recommendedWidth h d S+(2*h+4)*S+h+3)+3)*S:=by
  intro S w
  have h1:=RawPadding.padded_size_bound w N qs.length sizes qs
  have h2:=padded_cost_bound fr w
  have hsum:=Nat.add_le_add h1 h2
  rw [←Nat.mul_add] at hsum
  have hW:=weighted_width_bound N sizes qs fr
  have hF:RawPadding.factor w≤2*(recommendedWidth h d S+(2*h+4)*S+h+3)+3:=by
    unfold RawPadding.factor
    change w≤recommendedWidth h d S+(2*h+4)*S+h+3 at hW
    omega
  exact hsum.trans (Nat.mul_le_mul_right S hF)
end SharpSparseBases.Algorithm.Binary.AxisCompactWidth
