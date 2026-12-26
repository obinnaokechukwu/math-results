module
public import SharpSparseBases.AlgorithmMachinePivotBaseDot
public import SharpSparseBases.AlgorithmMachinePivotFullWidth
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotBaseDot
open SharpSparseBases.Algorithm WeightedGreedy Turing ConditionalTM2
open scoped BigOperators
variable {d R N:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def baseBox (rows:Finset (Fin R)) (z:GridTuple Z):GridBox R N Z:=⟨rows,fun i=>{z i},∅⟩
def axisWeight (D:ℕ) (mid:Fin d→ℕ) (W:ℕ):Recount.Label R N Z→ℕ
  | .inl _=>D | .inr (.inl q)=>mid q.1 | .inr (.inr _)=>W
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem axisWeight_exact (D:ℕ) (hD:0<D) (mid:Fin d→ℕ) (W:ℕ) (q:Recount.Label R N Z):
    (axisWeight D mid W q:ℚ)/D=WeightScan.labelCost (fun i=>(mid i:ℚ)/D) ((W:ℚ)/D) q:=by
  cases q with
  | inl x=>simp [axisWeight,WeightScan.labelCost,show (D:ℚ)≠0 by positivity]
  | inr q=>cases q <;> rfl
theorem base_exact (order:List (Recount.Label R N Z)) (ho:∀q,q∈order) (hn:order.Nodup)
    (rows:Finset (Fin R)) (z:GridTuple Z) (D:ℕ) (hD:0<D) (mid:Fin d→ℕ) (W:ℕ):
    WeightScan.clearedDot order (baseBox rows z) (axisWeight D mid W)=rows.card*D+∑ i,mid i:=by
  have h:=WeightScan.clearedDot_exact order ho hn (baseBox rows z) (axisWeight D mid W) D hD
    (fun i=>(mid i:ℚ)/D) ((W:ℚ)/D) (axisWeight_exact D hD mid W)
  unfold baseBox at h
  simp only [gridBoxCost,Finset.card_singleton,Finset.card_empty,Nat.cast_one,Nat.cast_zero,mul_one,mul_zero,add_zero] at h
  rw [←Finset.sum_div] at h
  have hd:(D:ℚ)≠0:=by positivity
  field_simp [hd] at h
  exact_mod_cast (show (WeightScan.clearedDot order (baseBox rows z) (axisWeight D mid W):ℚ)=
    (rows.card:ℚ)*D+∑i,(mid i:ℚ) by simpa [baseBox,mul_comm] using h)
theorem base_capacity_bound (d S P s n D W:ℕ) (mid:Fin d→ℕ)
    (hs:s≤P) (hn:n≤P)
    (hD:D≤2^AxisSelectedWeight.sourceWidth d S) (hW:W≤2^AxisSelectedWeight.sourceWidth d S)
    (hmid:∀i,mid i≤2^AxisSelectedWeight.sourceWidth d S):
    s*D+(∑ i,mid i)+n*W≤(2*P+d+1)*2^AxisSelectedWeight.sourceWidth d S:=by
  let u:=2^AxisSelectedWeight.sourceWidth d S
  have h0:s*D≤P*u:=Nat.mul_le_mul hs hD
  have h1:n*W≤P*u:=Nat.mul_le_mul hn hW
  have h2:(∑ i,mid i)≤d*u:=by
    calc _≤∑ _:Fin d,u:=Finset.sum_le_sum (fun i _=>hmid i)
         _=_:=by simp
  calc _≤P*u+d*u+P*u:=by omega
       _≤(2*P+d+1)*u:=by ring_nf;omega
theorem encoded_source_base (order:∀i,List (Z i))
    (ho:∀q:Recount.Label R N Z,q∈GreedyBox.canonicalOrder order)
    (hn:(GreedyBox.canonicalOrder (R:=R) (N:=N) order).Nodup)
    (rows:Finset (Fin R)) (z:GridTuple Z) (D:ℕ) (hD:0<D) (midWeights:Fin d→ℕ) (W w:ℕ)
    (hb:rows.card*D+∑i,midWeights i<2^w):
    let labels:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let weights:=labels.map (axisWeight D midWeights W)
    let row:=Bitmap.mask rows
    let mid:=GreedyBox.middleMask order (fun i=>{z i})
    let last:=Bitmap.mask (∅:Finset (Fin N))
    let src:=source row mid last (WeightScan.rawWeights w weights)
    ∃t≤setupPrice src+2*(row.length+mid.length+last.length)+13+WeightScan.clock w weights.length+1,∃out:Cfg,
      Ticks (TM2.step machine) t (cfg (some (.setup (.run (LocalRouteCopy.firstPhase 4)))) none
        (ready w row mid last (WeightScan.rawWeights w weights))) out ∧
      out.l=none ∧ out.stk (.child (.scan .running))=bits w (rows.card*D+∑i,midWeights i) ∧
      ∀ i,out.stk (.source i)=src i:=by
  intro labels weights row mid last src
  have he:row++mid++last=Recount.sourceRow labels (baseBox rows z):=(GreedyBox.boxMask_order order (baseBox rows z)).symm
  have hlen:(row++mid++last).length=weights.length:=by rw [he];simp [weights,Recount.sourceRow]
  have hvalue:WeightScan.dot (row++mid++last) weights=rows.card*D+∑i,midWeights i:=by
    rw [he]
    exact base_exact labels ho hn rows z D hD midWeights W
  obtain ⟨t,ht,out,hr,hl,hB,hsrc⟩:=encoded_base w row mid last weights hlen (by rw [hvalue];exact hb)
  change out.stk (.child (.scan .running))=bits w (WeightScan.dot (row++mid++last) weights) at hB
  rw [hvalue] at hB
  exact ⟨t,ht,out,hr,hl,hB,hsrc⟩
end SharpSparseBases.Algorithm.Binary.PivotBaseDot
