module
public import SharpSparseBases.AlgorithmMachineDescriptorDataBound
import Mathlib.Tactic

/-! Uniform explicit arithmetic dataBound for all three actual physical
source descriptor families. The per-record job validity and dimension
proofs come from the exact permuted source coefficient terms. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorDataBound
open RawScoreLoop DescriptorCanonicalRanks

def Dims (R C N B k V X:ℕ):Prop:=R≤X ∧ C≤X ∧ N≤X ∧ B≤X ∧ k+2≤X ∧ V≤X ∧ B*(N+4)+1≤V
theorem tuple_length {K:ℕ} (x:Fin K→ℕ) (X:ℕ) (h:∀i,x i≤X):
    (UnaryTupleRead.wire x).length≤K*(X+2):=by
  unfold UnaryTupleRead.wire
  rw [List.length_flatten,List.map_ofFn]
  simp only [Function.comp_def,UnaryTupleEmit.field,List.length_cons,List.length_append,List.length_replicate]
  rw [List.sum_ofFn]
  have hh:=Finset.sum_le_sum (s:=Finset.univ) (f:=fun i:Fin K=>x i+1+1) (g:=fun _=>X+2) (fun i _=>by have:=h i;omega)
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
theorem tuple_stream_bound {K:ℕ} (xs:List (Fin K→ℕ)) (X:ℕ)
    (hK:K≤5) (hn:xs.length≤X) (h:∀ x∈xs,∀ i,x i≤X):
    (DescriptorTupleLoop.wire xs).length≤contextP X:=by
  have hlen:(xs.flatMap UnaryTupleRead.wire).length≤xs.length*(K*(X+2)):=by
    induction xs with
    | nil=>simp
    | cons x xs ih=>
      have h₁:=tuple_length x X (h x (by simp))
      have h₂:=ih (by simp at hn;omega) (fun y hy=>h y (by simp [hy]))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have hmul:=Nat.mul_le_mul hn (Nat.mul_le_mul_right (X+2) hK)
  unfold DescriptorTupleLoop.wire contextP
  simp only [List.length_append,List.length_singleton]
  nlinarith
theorem hit_bound {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N)) (V idx:ℕ)
    (x:Fin R) (wire tail:List Bool) (ds:List ℕ)
    (hD:Dims R C N B k V X) (hlen:pre.length≤B) (hidx:idx≤X)
    (hjob:(DescriptorHitLoop.hitJob I x k u pre V idx).DimBounds ds X) (hvalid:(DescriptorHitLoop.hitJob I x k u pre V idx).Valid ds)
    (hw:wire.length≤streamP X) (ht:tail.length≤contextP X):
    DescriptorHitLoop.dataBound (P X) I marks y c i j a d k u pre V idx x wire tail:=by
  obtain ⟨hR,hC,hN,hB,hk,hV,hW⟩:=hD
  have hX:=X_le_context X
  have hcontext:contextP X≤P X:=by unfold P;omega
  have hfield:fieldLimit X≤P X:=by unfold P;omega
  have hstream:streamP X≤P X:=by unfold P;omega
  have hpre:(pre.map fun t=>t.2.val).length≤X:=by simp;omega
  have hrank:∀ z∈pre.map (fun t=>t.2.val),z≤X:=by
    intro z hz;obtain ⟨t,_,rfl⟩:=List.mem_map.mp hz;exact t.2.isLt.le.trans hN
  have hin:=inputLen_bound X I marks i.val j.val a.val d.val (pre.map fun t=>t.2.val) (B-pre.length) (k+2) (B*(N+4)+1)
    hR hC hN (i.isLt.le.trans hB) (j.isLt.le.trans hB) (a.isLt.le.trans hN) (d.isLt.le.trans hN) hpre hrank (Nat.sub_le _ _ |>.trans hB) hk (hW.trans hV)
  have hctx:=context_bound X false (B-pre.length) N C x.val y.val c.val i.val j.val a.val d.val k (k+2) (B*(N+4)+1) V u.num.natAbs idx
    (Nat.sub_le _ _ |>.trans hB) hN hC (x.isLt.le.trans hR) (y.isLt.le.trans hR) (c.isLt.le.trans hC) (i.isLt.le.trans hB)
    (j.isLt.le.trans hB) (a.isLt.le.trans hN) (d.isLt.le.trans hN) (by omega) hk (hW.trans hV) hV hidx
  refine ⟨hW,hin.trans hcontext,hk.trans (hX.trans hcontext),(hW.trans hV).trans (hX.trans hcontext),?_,?_,hw.trans hstream,ht.trans hcontext⟩
  · intro q;exact (fields_bound _ _ _ hjob hvalid q).trans hfield
  · intro q;rw [DescriptorHitLoop.context_exact];exact (hctx q).trans hcontext

theorem paired_bound {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N)) (V idx:ℕ)
    (p:DescriptorPairedLoop.Triple R C) (wire tail:List Bool) (ds:List ℕ)
    (hD:Dims R C N B k V X) (hlen:pre.length≤B) (hidx:idx≤X)
    (hjob:(DescriptorPairedLoop.pairJob I marks p k u pre V idx).DimBounds ds X) (hvalid:(DescriptorPairedLoop.pairJob I marks p k u pre V idx).Valid ds)
    (hw:wire.length≤streamP X) (ht:tail.length≤contextP X):
    DescriptorPairedLoop.dataBound (P X) I marks i j a d k u pre V idx p wire tail:=by
  obtain ⟨hR,hC,hN,hB,hk,hV,hW⟩:=hD
  have hX:=X_le_context X
  have hcontext:contextP X≤P X:=by unfold P;omega
  have hfield:fieldLimit X≤P X:=by unfold P;omega
  have hstream:streamP X≤P X:=by unfold P;omega
  have hpre:(pre.map fun t=>t.2.val).length≤X:=by simp;omega
  have hrank:∀ z∈pre.map (fun t=>t.2.val),z≤X:=by
    intro z hz;obtain ⟨t,_,rfl⟩:=List.mem_map.mp hz;exact t.2.isLt.le.trans hN
  have hin:=inputLen_bound X I marks i.val j.val a.val d.val (pre.map fun t=>t.2.val) (B-pre.length) (k+2) (B*(N+4)+1)
    hR hC hN (i.isLt.le.trans hB) (j.isLt.le.trans hB) (a.isLt.le.trans hN) (d.isLt.le.trans hN) hpre hrank (Nat.sub_le _ _ |>.trans hB) hk (hW.trans hV)
  have hctx:=context_bound X true (B-pre.length) N C p.2.1.val p.2.2.val p.1.val i.val j.val a.val d.val k (k+2) (B*(N+4)+1) V u.num.natAbs idx
    (Nat.sub_le _ _ |>.trans hB) hN hC (p.2.1.isLt.le.trans hR) (p.2.2.isLt.le.trans hR) (p.1.isLt.le.trans hC) (i.isLt.le.trans hB)
    (j.isLt.le.trans hB) (a.isLt.le.trans hN) (d.isLt.le.trans hN) (by omega) hk (hW.trans hV) hV hidx
  refine ⟨hW,hin.trans hcontext,hk.trans (hX.trans hcontext),(hW.trans hV).trans (hX.trans hcontext),?_,?_,hw.trans hstream,ht.trans hcontext⟩
  · intro q;exact (fields_bound _ _ _ hjob hvalid q).trans hfield
  · intro q;rw [DescriptorPairedLoop.context_exact];exact (hctx q).trans hcontext

theorem penalty_bound {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N)) (V idx:ℕ)
    (p:PenaltyTuple R B N) (wire tail:List Bool) (ds:List ℕ)
    (hD:Dims R C N B k V X) (hlen:pre.length≤B) (hidx:idx≤X)
    (hjob:(PenaltySourceState.penaltyJob I marks p k common J pre V idx).DimBounds ds X) (hvalid:(PenaltySourceState.penaltyJob I marks p k common J pre V idx).Valid ds)
    (hw:wire.length≤streamP X) (ht:tail.length≤contextP X):
    PenaltySourceState.dataBound (P X) I marks y c k common J pre V idx p wire tail:=by
  obtain ⟨hR,hC,hN,hB,hk,hV,hW⟩:=hD
  have hX:=X_le_context X
  have hcontext:contextP X≤P X:=by unfold P;omega
  have hfield:fieldLimit X≤P X:=by unfold P;omega
  have hstream:streamP X≤P X:=by unfold P;omega
  have hpre:(pre.map fun t=>t.2.val).length≤X:=by simp;omega
  have hrank:∀ z∈pre.map (fun t=>t.2.val),z≤X:=by
    intro z hz;obtain ⟨t,_,rfl⟩:=List.mem_map.mp hz;exact t.2.isLt.le.trans hN
  have hi:=p.2.1.isLt.le.trans hB
  have hj:=p.2.2.1.isLt.le.trans hB
  have ha:=p.2.2.2.1.isLt.le.trans hN
  have hd:=p.2.2.2.2.isLt.le.trans hN
  have hx:=p.1.isLt.le.trans hR
  have hin:=inputLen_bound X I marks p.2.1.val p.2.2.1.val p.2.2.2.1.val p.2.2.2.2.val (pre.map fun t=>t.2.val) (B-pre.length) (k+2) (B*(N+4)+1)
    hR hC hN hi hj ha hd hpre hrank (Nat.sub_le _ _ |>.trans hB) hk (hW.trans hV)
  have hctx:=context_bound X false (B-pre.length) N C p.1.val y.val c.val p.2.1.val p.2.2.1.val p.2.2.2.1.val p.2.2.2.2.val k (k+2) (B*(N+4)+1) V
    (DescriptorWeight.weight .penalty (PenaltySourceState.flag marks p) common J).natAbs idx
    (Nat.sub_le _ _ |>.trans hB) hN hC hx (y.isLt.le.trans hR) (c.isLt.le.trans hC) hi hj ha hd (by omega) hk (hW.trans hV) hV hidx
  have hPX:X≤P X:=hX.trans hcontext
  refine ⟨hW,hin.trans hcontext,hk.trans hPX,(hW.trans hV).trans hPX,hV.trans hPX,hN.trans hPX,hC.trans hPX,?_,?_,?_,hw.trans hstream,ht.trans hcontext,(ymarked_bound X marks hR hC hN).trans hcontext⟩
  · intro i;fin_cases i <;> first | exact hx.trans hPX | exact hi.trans hPX | exact hj.trans hPX | exact ha.trans hPX | exact hd.trans hPX
  · intro q;exact (fields_bound _ _ _ hjob hvalid q).trans hfield
  · intro q;rw [PenaltySourceState.context_exact];exact (hctx q).trans hcontext
end SharpSparseBases.Algorithm.Binary.DescriptorDataBound
