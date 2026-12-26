module
public import SharpSparseBases.AlgorithmMachinePenaltySourceLoop
public import SharpSparseBases.AlgorithmMachineDescriptorPermutedDimensions
import Mathlib.Tactic

/-! Uniform numeric bounds for the actual source descriptor contexts,
dense original mark tables, prefix and serial output. The source job
Validity/DimBounds are exact prior coefficient lemmas; no machine-cost
assumptions occur in the scalar majorant. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorDataBound
open RawScoreLoop
def contextP (X:ℕ):ℕ:=40*(X+1)^3
def streamP (X:ℕ):ℕ:=X*(packetLimit X+2)+1
def P (X:ℕ):ℕ:=contextP X+fieldLimit X+streamP X
theorem power_lower (X:ℕ):X+1≤(X+1)^3:=by
  calc
    X+1=(X+1)^1:=by simp
    _≤(X+1)^3:=Nat.pow_le_pow_right (by omega) (by decide)
theorem X_le_context (X:ℕ):X≤contextP X:=by unfold contextP;have H:=power_lower X;omega
theorem dense_length {R N:ℕ} (I:Fin R→Finset (Fin N)):(DenseRowRead.dense I).length=R*N:=by
  simp [DenseRowRead.dense,List.length_flatten,List.map_ofFn,Function.comp_def,DenseRowRead.row_length ]
theorem marked_length {R C N:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    (DenseRowRead.markedDense I marks).length=R*C*N:=dense_length _
theorem ymarked_length {R C N:ℕ} (marks:Fin R→Fin N→Finset (Fin C)):
    (CellMarkPenalty.table marks).length=R*N*C:=dense_length _
theorem prefix_length (ranks:List ℕ) (N:ℕ) (h:∀ z∈ranks,z≤N):
    (RawTokenStream.prefixWire ranks).length≤ranks.length*(N+2)+1:=by
  induction ranks with
  | nil=>simp [RawTokenStream.prefixWire]
  | cons x xs ih=>
    have hx:=h x (by simp)
    have hxs:=ih (fun z hz=>h z (by simp [hz]))
    simp only [RawTokenStream.prefixWire,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    rw [RawTokenStream.token_length]
    omega
theorem inputLen_bound {R C N:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (i j a d:ℕ) (ranks:List ℕ) (l b w:ℕ)
    (hR:R≤X) (hC:C≤X) (hN:N≤X) (hi:i≤X) (hj:j≤X) (ha:a≤X) (hd:d≤X)
    (hpre:ranks.length≤X) (hrank:∀ z∈ranks,z≤X) (hl:l≤X) (hb:b≤X) (hw:w≤X):
    DescriptorFactor.inputLen I marks i j a d ranks l b w≤contextP X:=by
  have hprefix:=prefix_length ranks X hrank
  have hpre':ranks.length*(X+2)≤X*(X+2):=Nat.mul_le_mul_right _ hpre
  have hDN:R*N≤X*X:=Nat.mul_le_mul hR hN
  have hDM:R*C*N≤X*X*X:=Nat.mul_le_mul (Nat.mul_le_mul hR hC) hN
  unfold DescriptorFactor.inputLen contextP
  rw [dense_length,marked_length]
  nlinarith
theorem ymarked_bound {R C N:ℕ} (X:ℕ) (marks:Fin R→Fin N→Finset (Fin C)) (hR:R≤X) (hC:C≤X) (hN:N≤X):
    (CellMarkPenalty.table marks).length≤contextP X:=by
  have h:=Nat.mul_le_mul (Nat.mul_le_mul hR hN) hC
  rw [ymarked_length]
  unfold contextP
  nlinarith
theorem capLen (paired:Bool) (k:ℕ):(OdometerInit.capsWire (DescriptorFields.shape paired k)).length≤2*k+11:=by
  cases paired <;> simp [OdometerInit.capsWire,OdometerInit.capRecord,DescriptorFields.shape] <;> omega
theorem queryLen (paired:Bool) (k b:ℕ):(AddressPair.degreeSingle b (DescriptorFields.shape paired k)).length≤8*b+9:=by
  rw [AddressPair.degreeSingle_length]
  cases paired <;> simp [DescriptorFields.shape] <;> omega
set_option linter.unusedTactic false in
theorem context_bound (X:ℕ) (paired:Bool) (l N C x y c i j a d k b w V num idx:ℕ)
    (hl:l≤X) (hN:N≤X) (hC:C≤X) (hx:x≤X) (hy:y≤X) (hc:c≤X) (hi:i≤X) (hj:j≤X) (ha:a≤X) (hd:d≤X)
    (hk:k≤X) (hb:b≤X) (hw:w≤X) (hV:V≤X) (hidx:idx≤X):
    ∀ q,(DescriptorContext.context paired l N C x y c i j a d k b w V num idx q).length≤contextP X:=by
  intro q
  have hA:=capLen paired k
  have hB:=queryLen paired k b
  have hX:=X_le_context X
  have h0:2*k+11≤contextP X:=by unfold contextP;have H:=power_lower X;omega
  have h1:8*b+9≤contextP X:=by unfold contextP;have H:=power_lower X;omega
  have h2:2≤contextP X:=by unfold contextP;have H:=power_lower X;omega
  have hp:V-w≤X:=Nat.sub_le _ _ |>.trans hV
  fin_cases q <;> first
  | exact (Nat.zero_le _)
  | exact hl.trans hX
  | exact hN.trans hX
  | exact hC.trans hX
  | exact hx.trans hX
  | exact hy.trans hX
  | exact hc.trans hX
  | exact hi.trans hX
  | exact hj.trans hX
  | exact ha.trans hX
  | exact hd.trans hX
  | exact (hA.trans h0)
  | exact (hB.trans h1)
  | exact h2
  | (simp [DescriptorContext.context,bits_length];omega)
end SharpSparseBases.Algorithm.Binary.DescriptorDataBound
