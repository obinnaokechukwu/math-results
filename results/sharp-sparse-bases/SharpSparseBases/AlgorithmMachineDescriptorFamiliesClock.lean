module
public import SharpSparseBases.AlgorithmMachineDescriptorFamiliesFinite
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFamilies
open Turing CountedStackCompiler StackLinker LocalOdometer
open DescriptorCanonicalRanks DescriptorRanks DescriptorDataBound DescriptorFamilyLayout
open DescriptorRankConsumer (rankPrice initialRank)
open DescriptorRankStream (hitRoute pairRoute penaltyRoute)

def rankP (K X:ℕ):ℕ:=K*(2*X+4)+1+1+K+1+X^K*UnaryTupleLoop.stepBound K X+2
def familyP (X:ℕ):ℕ:=rankP 3 X+X*(DescriptorTupleEmit.cycleClock 3 (P X)+1)+3+
      (rankP 5 X+X*(PenaltySourceState.cycleClock (P X)+1)+3)+
      (rankP 1 X+X*(DescriptorTupleEmit.cycleClock 1 (P X)+1)+3)+1
private theorem prod_bound (xs:List ℕ) (W:ℕ) (h:∀x∈xs,x≤W):xs.prod≤W^xs.length:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    simp only [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun y hy=>h y (by simp [hy])))
theorem rank_price_bound {K:ℕ} (hK:0<K) (route:Fin K→Fin 4) (D:Fin 4→ℕ) (X:ℕ)
    (hD:∀ i,D i≤X) (hr:∀ i,0<D (route i)):
    rankPrice hK route D X≤rankP K X:=by
  have hf:=DescriptorTupleEmit.fanout_bound route ⟨0,hK⟩ (DescriptorRadixInit.words D) X (by intro i;simpa [DescriptorRadixInit.words] using hD i)
  have hc:capacity (initialState (fun i=>D (route i)))≤X^K:=by
    rw [initial_capacity _ hr]
    have h:=prod_bound (List.ofFn fun i=>D (route i)) X (by
      intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact hD (route i))
    simpa using h
  have hmul:=Nat.mul_le_mul_right (UnaryTupleLoop.stepBound K X) hc
  unfold rankPrice rankP
  simp only [Nat.sub_zero] at hf
  omega

theorem candidate_clock_bound {R C N B:ℕ} (X g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken B N)) (x:ColumnToken B N) (hpre:pre.length<B) (hN:0<N)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let D:=DescriptorRadixInit.dim R C N B
    let hs:=hits R hR
    let ps:=penalties R B N hP
    let ks:=pairs R C hK
    rankPrice (by decide : 0<3) pairRoute D X+ks.length*(DescriptorTupleEmit.cycleClock 3 (P X)+1)+3+
      (rankPrice (by decide : 0<5) penaltyRoute D X+ps.length*(PenaltySourceState.cycleClock (P X)+1)+3)+
      (rankPrice (by decide : 0<1) hitRoute D X+hs.length*(DescriptorTupleEmit.cycleClock 1 (P X)+1)+3)+1≤familyP X:=by
  intro D hs ps ks
  have hd:=context_dims R C N B g k X hRX hCX hNX hX
  have hD:∀i,D i≤X:=by intro i;fin_cases i <;> first | exact hRX | exact hCX | exact hNX | exact hd.2.2.2.1
  have hCount:hs.length+ps.length+ks.length≤X:=by
    have h:=(candidate_dims hN g k I marks pre x hpre X hX hR hP hK).1
    simpa [DescriptorActualTerms.terms,hs,ps,ks,Nat.add_assoc] using h
  have h1:=rank_price_bound (by decide :0<1) hitRoute D X hD (by intro i;have hh:=congrFun (DescriptorRankStream.hit_rad R C N B) i;change 0 < D (hitRoute i); exact (show 0 < D (hitRoute i) by change 0 < DescriptorRadixInit.dim R C N B (hitRoute i); rw [show DescriptorRadixInit.dim R C N B (hitRoute i)=_ from hh]; exact hR i))
  have h3:=rank_price_bound (by decide :0<3) pairRoute D X hD (by intro i;have hh:=congrFun (DescriptorRankStream.pair_rad R C N B) i;change 0 < D (pairRoute i); exact (show 0 < D (pairRoute i) by change 0 < DescriptorRadixInit.dim R C N B (pairRoute i); rw [show DescriptorRadixInit.dim R C N B (pairRoute i)=_ from hh]; exact hK i))
  have h5:=rank_price_bound (by decide :0<5) penaltyRoute D X hD (by intro i;have hh:=congrFun (DescriptorRankStream.penalty_rad R C N B) i;change 0 < D (penaltyRoute i); exact (show 0 < D (penaltyRoute i) by change 0 < DescriptorRadixInit.dim R C N B (penaltyRoute i); rw [show DescriptorRadixInit.dim R C N B (penaltyRoute i)=_ from hh]; exact hP i))
  have hm1:=Nat.mul_le_mul_right (DescriptorTupleEmit.cycleClock 1 (P X)+1) (show hs.length≤X by omega)
  have hm3:=Nat.mul_le_mul_right (DescriptorTupleEmit.cycleClock 3 (P X)+1) (show ks.length≤X by omega)
  have hm5:=Nat.mul_le_mul_right (PenaltySourceState.cycleClock (P X)+1) (show ps.length≤X by omega)
  unfold familyP
  omega
theorem context_input_bound {R C N B:ℕ} (X k common:ℕ) (J:ℤ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (pre:List (ColumnToken B N)) (V idx:ℕ)
    (hd:Dims R C N B k V X) (hpre:pre.length≤B) (hidx:idx≤X):
    Bounded (state I marks y c k common J pre V idx [false]
      (initialRank (K:=1) (DescriptorRadixInit.dim R C N B)).stk
      (initialRank (K:=3) (DescriptorRadixInit.dim R C N B)).stk
      (initialRank (K:=5) (DescriptorRadixInit.dim R C N B)).stk) (contextP X):=by
  obtain ⟨hR,hC,hN,hB,hk,hV,hw⟩:=hd
  have hX:=X_le_context X
  have hsmall:1≤contextP X:=by unfold contextP;have:=power_lower X;omega
  have hcap:∀ b,(OdometerInit.capsWire (DescriptorFields.shape b k)).length≤contextP X:=by
    intro b;have h:=capLen b k;unfold contextP;have:=power_lower X;omega
  have hquery:∀ b,(AddressPair.degreeSingle (k+2) (DescriptorFields.shape b k)).length≤contextP X:=by
    intro b;have h:=queryLen b k (k+2);unfold contextP;have:=power_lower X;omega
  have hy:y.val≤X:=y.isLt.le.trans hR
  have hc:c.val≤X:=c.isLt.le.trans hC
  have hctx:=context_bound X false (B-pre.length) N C 0 y.val c.val 0 0 0 0 k (k+2) (B*(N+4)+1) V 0 0
    ((Nat.sub_le ..).trans hB) hN hC (Nat.zero_le _) hy hc (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (by omega) hk (hw.trans hV) hV (Nat.zero_le _)
  have hblank:∀ q,(PenaltySourceState.blank y c k pre V idx q).length≤contextP X:=by
    intro q;by_cases h19:q=19
    · subst q;simpa [PenaltySourceState.blank] using hidx.trans hX
    · by_cases h18:q=18
      · subst q;simp [PenaltySourceState.blank]
      · simpa [PenaltySourceState.blank,Function.update_of_ne h19,Function.update_of_ne h18,PenaltySourceState.baseContext] using hctx q
  have hprefix: (RawTokenStream.prefixWire (pre.map fun t=>t.2.val)).length≤contextP X:=by
    have h:=prefix_length (pre.map fun t=>t.2.val) X (by
      intro i hi;obtain ⟨t,_,rfl⟩:=List.mem_map.mp hi;exact t.2.isLt.le.trans hN)
    rw [List.length_map] at h
    have hm:=Nat.mul_le_mul_right (X+2) (hpre.trans hB)
    unfold contextP
    nlinarith
  have hI:(DenseRowRead.dense I).length≤contextP X:=by
    rw [dense_length];have hm:=Nat.mul_le_mul hR hN;unfold contextP;nlinarith
  have hM:(DenseRowRead.markedDense I marks).length≤contextP X:=by
    rw [marked_length];have hm:=Nat.mul_le_mul (Nat.mul_le_mul hR hC) hN;unfold contextP;nlinarith
  have hY:=ymarked_bound X marks hR hC hN
  have hbase:∀ z,(baseState I marks y c k common J pre V idx [false] z).length≤contextP X:=by
    intro z
    cases z with
    | base z=>cases z with
      | none=>exact Nat.zero_le _
      | some z=>cases z with
        | source q=>exact hblank q
        | work=>exact Nat.zero_le _
        | child q=>cases q with
          | core q=>cases q with
            | raw q=>cases q <;> first | exact Nat.zero_le _ | exact hprefix
            | desc q=>cases q <;> first | exact Nat.zero_le _ | exact hI | exact hM
            | _=>exact Nat.zero_le _
          | writer q=>cases q <;> first | exact Nat.zero_le _ | exact hsmall
    | pchild z=>
      change (PenaltyContext.persistent (CellMarkPenalty.table marks) z).length≤contextP X
      unfold PenaltyContext.persistent
      split <;> first | exact hY | exact Nat.zero_le _
    | mag o=>
      change ((bits V (DescriptorWeight.mag common J o)).reverse).length≤contextP X
      simpa only [List.length_reverse,bits_length] using hV.trans hX
    | _=>exact Nat.zero_le _
  intro z
  cases z with
  | base z=>exact hbase z
  | pairCap=>exact hcap true
  | pairQuery=>exact hquery true
  | dim i=>
    have hi:DescriptorRadixInit.dim R C N B i≤X:=by fin_cases i <;> first | exact hR | exact hC | exact hN | exact hB
    simpa [state,owners,DescriptorRadixInit.words] using hi.trans hX
  | hitRank z | pairRank z | penaltyRank z=>cases z with
    | od z=>cases z <;> exact Nat.zero_le _
    | out=>exact hsmall
    | work=>exact Nat.zero_le _
  | _=>exact Nat.zero_le _
end SharpSparseBases.Algorithm.Binary.DescriptorFamilies
