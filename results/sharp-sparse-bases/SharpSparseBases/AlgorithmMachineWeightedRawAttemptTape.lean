module
public import SharpSparseBases.AlgorithmMachineWeightedRawAttemptFinite
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedTrialPrefix
open Turing Turing.TM2to1 CountedStackCompiler StackLinker ConditionalTM2
open CountedTapeShuttle (TapeCfg)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open SharpSparseBases.Algorithm
open WeightedGreedy DescriptorCandidateCycle WeightedPrefixJoin DescriptorInitialPair DescriptorInitialTerms DescriptorCanonicalRanks DescriptorRanks DescriptorDataBound
open DescriptorRankConsumer (rankPrice)
open DescriptorRankStream (hitRoute pairRoute penaltyRoute)
def initialP (X:ℕ):ℕ:=DescriptorFamilies.familyP X+2*X+2+X*(2*(2*X+4)+4)+2+(X*RawScoreLoop.scalarJobPrice X+2+5*X+8)+4
theorem priceJ_bound {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (g k:ℕ) (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    priceJ X I marks g k hR hP≤ initialP X:=by
  let V:=RawScoreLoop.initialWidth R C N B g k
  let ts:=jterms (B:=B) g k I marks hR hP
  let ds:=List.replicate ts.length 1
  let jobs:=RawScoreLoop.sourceJobs (k+2) (N+4) 0 (9*(N+1)) V ([]:List (ColumnToken B N)) (columnSupports B N) ts
  let D:=DescriptorRadixInit.dim R C N B
  obtain ⟨hts,hjobs⟩:=initial_perm_dims g k I marks false ts (j_perm g k I marks hR hP) X hX
  have hts':ts.length≤X:=hts
  have hLen:jobs.length=ts.length:=by simp [jobs,RawScoreLoop.sourceJobs]
  have hJ':(hits R hR).length+(penalties R B N hP).length≤X:=by simpa [ts,jterms] using hts'
  have hscore:RawScoreLoop.price ds jobs≤X*RawScoreLoop.scalarJobPrice X+2:=by
    have hh:=RawScoreLoop.uniform_price ds jobs X hjobs
    rw [hLen] at hh
    exact hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hts') _)
  have hV:V≤X:=by change PrefixSelect.integerCandidateWidth R C N B g k≤X;unfold RawArgmax.integerScalar at hX;omega
  have hrec:(OnesWire.oneRecord V).length≤2*X+4:=by rw [OnesWire.record_length];omega
  have hm:=Nat.mul_le_mul hts' (show 2*(OnesWire.oneRecord V).length+4≤2*(2*X+4)+4 by omega)
  have hd:=DescriptorFamilies.context_dims R C N B g k X hRX hCX hNX hX
  have hD:∀i,D i≤X:=by intro i;fin_cases i <;> first | exact hRX | exact hCX | exact hNX | exact hd.2.2.2.1
  have h1:=DescriptorFamilies.rank_price_bound (by decide :0<1) hitRoute D X hD (by intro i;have hh:=congrFun (DescriptorRankStream.hit_rad R C N B) i;change 0<DescriptorRadixInit.dim R C N B (hitRoute i);rw [hh];exact hR i)
  have h5:=DescriptorFamilies.rank_price_bound (by decide :0<5) penaltyRoute D X hD (by intro i;have hh:=congrFun (DescriptorRankStream.penalty_rad R C N B) i;change 0<DescriptorRadixInit.dim R C N B (penaltyRoute i);rw [hh];exact hP i)
  have hm1:=Nat.mul_le_mul_right (DescriptorTupleEmit.cycleClock 1 (P X)+1) (show (hits R hR).length≤X by omega)
  have hm5:=Nat.mul_le_mul_right (PenaltySourceState.cycleClock (P X)+1) (show (penalties R B N hP).length≤X by omega)
  unfold priceJ initialP DescriptorFamilies.familyP
  dsimp only
  change rankPrice (by decide :0<5) penaltyRoute D X+(penalties R B N hP).length*(PenaltySourceState.cycleClock (P X)+1)+3+
    (rankPrice (by decide :0<1) hitRoute D X+(hits R hR).length*(DescriptorTupleEmit.cycleClock 1 (P X)+1)+3)+1+
    (2*V+2+ts.length*(2*(OnesWire.oneRecord V).length+4)+2)+(RawScoreLoop.price ds jobs+5*V+8)≤_
  omega
theorem priceK_bound {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (g k:ℕ) (hK:∀q,0<pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    priceK (B:=B) X I marks g k hK≤ initialP X:=by
  let V:=RawScoreLoop.initialWidth R C N B g k
  let ts:=kterms (B:=B) k I marks hK
  let ds:=List.replicate ts.length 1
  let jobs:=RawScoreLoop.sourceJobs (k+2) (N+4) 0 (9*(N+1)) V ([]:List (ColumnToken B N)) (columnSupports B N) ts
  let D:=DescriptorRadixInit.dim R C N B
  obtain ⟨hts,hjobs⟩:=initial_perm_dims g k I marks true ts (k_perm k I marks hK) X hX
  have hts':ts.length≤X:=hts
  have hLen:jobs.length=ts.length:=by simp [jobs,RawScoreLoop.sourceJobs]
  have hK':(pairs R C hK).length≤X:=by simpa [ts,kterms] using hts'
  have hscore:RawScoreLoop.price ds jobs≤X*RawScoreLoop.scalarJobPrice X+2:=by
    have hh:=RawScoreLoop.uniform_price ds jobs X hjobs
    rw [hLen] at hh
    exact hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hts') _)
  have hV:V≤X:=by change PrefixSelect.integerCandidateWidth R C N B g k≤X;unfold RawArgmax.integerScalar at hX;omega
  have hrec:(OnesWire.oneRecord V).length≤2*X+4:=by rw [OnesWire.record_length];omega
  have hm:=Nat.mul_le_mul hts' (show 2*(OnesWire.oneRecord V).length+4≤2*(2*X+4)+4 by omega)
  have hd:=DescriptorFamilies.context_dims R C N B g k X hRX hCX hNX hX
  have hD:∀i,D i≤X:=by intro i;fin_cases i <;> first | exact hRX | exact hCX | exact hNX | exact hd.2.2.2.1
  have h3:=DescriptorFamilies.rank_price_bound (by decide :0<3) pairRoute D X hD (by intro i;have hh:=congrFun (DescriptorRankStream.pair_rad R C N B) i;change 0<DescriptorRadixInit.dim R C N B (pairRoute i);rw [hh];exact hK i)
  have hm3:=Nat.mul_le_mul_right (DescriptorTupleEmit.cycleClock 3 (P X)+1) hK'
  unfold priceK initialP DescriptorFamilies.familyP
  dsimp only
  change rankPrice (by decide :0<3) pairRoute D X+(pairs R C hK).length*(DescriptorTupleEmit.cycleClock 3 (P X)+1)+4+
    (2*V+2+ts.length*(2*(OnesWire.oneRecord V).length+4)+2)+(RawScoreLoop.price ds jobs+5*V+8)≤_
  omega

def invInputP (X:ℕ):ℕ:=X^3+X^2+X+1
def wordP (X:ℕ):ℕ:=invInputP X+4*WeightedTrialInventory.priceP X+X
theorem scalar_bounds {R C N B g k X:ℕ} (hR:0<R) (hX:RawArgmax.integerScalar R C N B g k≤X):
    B≤X ∧ g≤X ∧ k≤X ∧ PrefixSelect.integerCandidateWidth R C N B g k≤X ∧ 1≤X:=by
  have hV:=WeightedScale.source_width (C:=C) (N:=N) (b:=B) (g:=g) (k:=k) hR
  unfold RawScoreLoop.integerWidth signedTermWidth at hV
  unfold RawArgmax.integerScalar at hX
  omega
theorem inventory_input_bound (R C N B g k X:ℕ) (di dm dy:List Bool)
    (hR:R≤X) (hC:C≤X) (hN:N≤X) (hB:B≤X) (hg:g≤X) (hk:k≤X) (hX:1≤X)
    (hdi:di.length≤ invInputP X) (hdm:dm.length≤ invInputP X) (hdy:dy.length≤ invInputP X):
    Bounded (WeightedTrialInventory.input R C N B g k di dm dy).stk (invInputP X):=by
  have hb:=DescriptorArithmeticCircuit.seed_bound R C N B g k X hR hC hN hB hg hk hX
  intro q
  cases q with
  | ar q=>cases q with
    | source i=>
      change (UnaryHornerGate.tok (WeightedTrialInventory.rawSeed R C N B g k i)).length≤_
      by_cases hi:i=7
      · subst i;exact Nat.zero_le _
      · rw [WeightedTrialInventory.rawSeed,Function.update_of_ne hi]
        have hh:=hb i
        change (List.replicate (DescriptorArithmeticCircuit.seed R C N B g k i) false).length≤_
        rw [List.length_replicate]
        unfold invInputP
        omega
    | _=>exact Nat.zero_le _
  | ctx q=>cases q <;> exact Nat.zero_le _
  | scalar q=>cases q <;> exact Nat.zero_le _
  | tableI=>exact hdi
  | tableM=>exact hdm
  | tableY=>exact hdy
  | _=>exact Nat.zero_le _
theorem inventory_source_input_bound {R C N B:ℕ} (X g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hR:0<R) (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    Bounded (WeightedTrialInventory.input R C N B g k (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks)).stk (invInputP X):=by
  obtain ⟨hB,hg,hk,hV,h1⟩:=scalar_bounds hR hX
  have hm:R*N≤X^2:=by rw [pow_two];gcongr
  have hM:R*C*N≤X^3:=by rw [pow_succ,pow_two];gcongr
  apply inventory_input_bound R C N B g k X _ _ _ hRX hCX hNX hB hg hk h1
  · rw [dense_length];unfold invInputP;omega
  · rw [marked_length];unfold invInputP;omega
  · rw [ymarked_length,show R*N*C=R*C*N by ring];unfold invInputP;omega
theorem source_words_bound {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ) (hy:y.val=0) (hc:c.val=0)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let wI:=DescriptorInitialPair.sourceWords I marks y c g k hR hP hK
    let wP:=DescriptorPrefixInput.source I marks y c g k hR hP hK
    (∀j,(wI j).length≤wordP X) ∧ (∀j,(wP j).length≤wordP X):=by
  intro wI wP
  have hr:0<R:=Nat.zero_lt_of_lt y.isLt
  obtain ⟨hB,hg,hk,hV,h1⟩:=scalar_bounds hr hX
  have hi:=inventory_source_input_bound X g k I marks hr hRX hCX hNX hX
  have hprice:=WeightedTrialInventory.price_bound R C N B g k X hRX hCX hNX hB hg hk h1
  have hrn:=WeightedTrialInventory.encoded R C N B g k (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks) hr
  have hh:=run_bound _ hrn (invInputP X) 4 hi WeightedTrialInventory.stack_calls
  have hb:Bounded (WeightedTrialInventory.output R C N B g k (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks)).stk (wordP X):=by
    apply bound_mono hh
    unfold wordP
    have hm:=Nat.mul_le_mul_right 4 hprice
    omega
  have hI:∀j,(wI j).length≤wordP X:=by
    intro j
    have he:=WeightedTrialInventory.source_view I marks y c g k hy hc hR hP hK j
    change _ = wI j at he
    rw [←he]
    exact hb _
  refine ⟨hI,?_⟩
  have hv:=WeightedTrialInventory.trial_view I marks y c g k hy hc hR hP hK
  intro j
  cases j with
  | shared j=>exact hI j
  | jmag | common=>simp [wP,DescriptorPrefixInput.source,bits_length];unfold wordP;omega
  | remaining=>
    have e:=congrFun hv WeightedPrefixJoin.Bank.remaining
    change List.map id _=wP .remaining at e
    rw [List.map_id] at e
    rw [←e];exact hb _
  | idx=>
    have e:=congrFun hv WeightedPrefixJoin.Bank.index
    change List.map id _=wP .idx at e
    rw [List.map_id] at e
    rw [←e];exact hb _
  | den=>
    have e:=congrFun hv WeightedPrefixJoin.Bank.den
    change List.map id _=wP .den at e
    rw [List.map_id] at e
    rw [←e];exact hb _
def prefixP (X:ℕ):ℕ:=
    Fintype.card DescriptorInitialPair.Bank*(2*wordP X+4)+2+2*initialP X+
      20*X^2+18*X+14+(4*X+11+Fintype.card DescriptorPrefixInput.PBank*(2*wordP X+4)+2+
      X*DescriptorPrefixRepeat.roundP X (DescriptorCandidateCycle.outputP X))+1
theorem price_source_bound {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ) (hy:y.val=0) (hc:c.val=0)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let wI:=DescriptorInitialPair.sourceWords I marks y c g k hR hP hK
    let wP:=DescriptorPrefixInput.source I marks y c g k hR hP hK
    let U:=DescriptorCandidateCycle.outputP X
    DescriptorInitialPair.fanPrice wI+priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+
      20*V^2+18*V+14+(4*V+11+DescriptorPrefixInput.fanPrice wP+B*DescriptorPrefixRepeat.roundP X U)+1≤prefixP X:=by
  intro V wI wP U
  obtain ⟨hB,hg,hk,hV,h1⟩:=scalar_bounds (Nat.zero_lt_of_lt y.isLt) hX
  obtain ⟨hI,hP'⟩:=source_words_bound X I marks y c g k hy hc hR hP hK hRX hCX hNX hX
  have hi:DescriptorInitialPair.fanPrice wI≤Fintype.card DescriptorInitialPair.Bank*(2*wordP X+4)+2:=by
    unfold DescriptorInitialPair.fanPrice
    have h:=DescriptorTupleEmit.fanout_bound DescriptorInitialPair.routes ⟨0,by
      let h:Nonempty DescriptorInitialPair.Bank:=⟨.inl (false,.gen .pairCap)⟩
      exact Fintype.card_pos⟩ (DescriptorInitialPair.inputs wI) (wordP X) (fun i=>hI _)
    simp only [Nat.sub_zero] at h
    omega
  have hp:DescriptorPrefixInput.fanPrice wP≤Fintype.card DescriptorPrefixInput.PBank*(2*wordP X+4)+2:=by
    unfold DescriptorPrefixInput.fanPrice
    have h:=DescriptorTupleEmit.fanout_bound DescriptorPrefixInput.routes ⟨0,by
      let h:Nonempty DescriptorPrefixInput.PBank:=⟨.inl .out⟩
      exact Fintype.card_pos⟩ (DescriptorPrefixInput.inputs wP) (wordP X) (fun i=>hP' _)
    simp only [Nat.sub_zero] at h
    omega
  have hj:=priceJ_bound X I marks g k hR hP hRX hCX hNX hX
  have hK':=priceK_bound (B:=B) X I marks g k hK hRX hCX hNX hX
  have hb:=Nat.mul_le_mul_right (DescriptorPrefixRepeat.roundP X U) hB
  have hv:V^2≤X^2:=Nat.pow_le_pow_left hV 2
  unfold prefixP
  change V≤X at hV
  change B*DescriptorPrefixRepeat.roundP X U≤X*DescriptorPrefixRepeat.roundP X (DescriptorCandidateCycle.outputP X) at hb
  omega
theorem encoded_source_one_tape {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ) (hg:0<g) (hk:0<k)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let wI:=sourceWords I marks y c g k hR hP hK
    let wP:=DescriptorPrefixInput.source I marks y c g k hR hP hK
    let ok:=decide (0<Jmean B g k I marks ∧ 0<Kmean B k I marks)

    ∃ s:WeightedPrefixJoin.Bank→List Bool,∃ tape:TapeCfg WeightedPrefixJoin.Alphabet Phase WeightedPrefixJoin.Register,∃ n≤tapeClock (wordP X) (prefixP X),
      TrCfg (cfg none (some ok) s) tape ∧
      Ticks (TM1.step (tr (machine g k))) n (packedTape (wordP X) (input wI (wP .remaining) (wP .idx) (wP .den))) tape ∧
      (if ok then ∃ word:List (ColumnToken B N),word.length=B ∧ chooseScore (signedTerms B g k I marks) [] (columnSupports B N)=some word ∧
        s prefixOwner=PrefixRankAppend.wire (PrefixSelect.ranks word) else s prefixOwner=[]):=by
  intro wI wP ok
  obtain ⟨n,hn,s,ht,ho⟩:=encoded_source X I marks y c i j a d g k hg hk hy hc hi hj ha hd hR hP hK hRX hCX hNX hX
  have hb:=price_source_bound X I marks y c g k hy hc hR hP hK hRX hCX hNX hX
  obtain ⟨hI,hP'⟩:=source_words_bound X I marks y c g k hy hc hR hP hK hRX hCX hNX hX
  have hi:Bounded (input wI (wP .remaining) (wP .idx) (wP .den)).stk (wordP X):=by
    intro b
    cases b with
    | initial b=>cases b with
      | source j=>exact hI _
      | _=>exact Nat.zero_le _
    | remaining=>exact hP' .remaining
    | index=>exact hP' .idx
    | den=>exact hP' .den
    | _=>exact Nat.zero_le _
  obtain ⟨tape,t,htr,hrel,hstep⟩:=ordinary_run g k _ _ n (wordP X) (prefixP X) ht (hn.trans hb) hi
  exact ⟨s,tape,t,htr,hrel,hstep,ho⟩
end SharpSparseBases.Algorithm.Binary.WeightedTrialPrefix

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedRawAttempt
open Turing Turing.TM2to1 CountedStackCompiler StackLinker ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm WeightedGreedy
open DescriptorCanonicalRanks DescriptorCandidateCycle
open DescriptorInitialPair (sourceWords priceJ priceK)
open WeightedGreedyRoute (greedyBound)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def inputP (X t M L:ℕ):ℕ:=WeightedTrialPrefix.invInputP X+t+M+L
def priceP (X t M:ℕ):ℕ:=WeightedTrialInventory.priceP X+WeightedTrialPrefix.prefixP X+
    greedyBound X X X X t M+2+3*(X+M+X)+8+1
theorem greedy_mono {R C N B X:ℕ} (t M:ℕ) (hR:R≤X) (hC:C≤X) (hN:N≤X) (hB:B≤X):
    greedyBound R C N B t M≤greedyBound X X X X t M:=by
  unfold greedyBound WeightedGreedyRoute.sourceBound GreedyBox.uniformPrice GreedyRows.polynomial GreedyRows.headBound RowCoverRow.priceHead RowCoverSite.readPrice
  gcongr

theorem source_clock_bound {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k t M:ℕ) (hy:y.val=0) (hc:c.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let wI:=sourceWords I marks y c g k hR hP hK
    let wP:=DescriptorPrefixInput.source I marks y c g k hR hP hK
    let U:=outputP X
    WeightedTrialInventory.price R C N B g k+
      (DescriptorInitialPair.fanPrice wI+priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+
      20*V^2+18*V+14+(4*V+11+DescriptorPrefixInput.fanPrice wP+B*DescriptorPrefixRepeat.roundP X U)+1+
      greedyBound R C N B t M+2+3*(R+M+N)+8)+1≤priceP X t M:=by
  intro V wI wP U
  obtain ⟨hB,hgX,hkX,hV,h1⟩:=WeightedTrialPrefix.scalar_bounds (Nat.zero_lt_of_lt y.isLt) hX
  have hInv:=WeightedTrialInventory.price_bound R C N B g k X hRX hCX hNX hB hgX hkX h1
  have hPre:=WeightedTrialPrefix.price_source_bound X I marks y c g k hy hc hR hP hK hRX hCX hNX hX
  have hGreedy:=greedy_mono t M hRX hCX hNX hB
  change DescriptorInitialPair.fanPrice wI+priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+
      20*V^2+18*V+14+(4*V+11+DescriptorPrefixInput.fanPrice wP+B*DescriptorPrefixRepeat.roundP X U)+1≤WeightedTrialPrefix.prefixP X at hPre
  unfold priceP
  omega
theorem source_input_bound {R C N B:ℕ} (X g k t:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (mid out:List Bool) (hR:0<R) (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    Bounded (input R C N B g k t (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks) mid out).stk (inputP X t mid.length out.length):=by
  have hInventory:=WeightedTrialPrefix.inventory_source_input_bound X g k I marks hR hRX hCX hNX hX
  intro j
  cases j with
  | inventory j=>exact (hInventory j).trans (by unfold inputP;omega)
  | threshold=>change (List.replicate t false).length≤_;rw [List.length_replicate];unfold inputP;omega
  | middle=>change mid.length≤_;unfold inputP;omega
  | out=>change out.length≤_;unfold inputP;omega
  | _=>exact Nat.zero_le _
theorem ordinary_run (g k:ℕ) (a b:Cfg) (n L T:ℕ)
    (h:Ticks (TM2.step (machine g k)) n a b) (hn:n≤T) (hB:Bounded a.stk L):
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤WeightedTrialPrefix.tapeClock L T,
      TrCfg b z ∧ Ticks (TM1.step (tr (machine g k))) t (packedTape L a) z:=by
  obtain ⟨z,t,ht,hrel,htrace⟩:=translate_run _ h (packedTape_related _ _ hB) _ 6 hB (stack_calls g k)
  refine ⟨z,t,ht.trans ?_,hrel,htrace⟩
  unfold WeightedTrialPrefix.tapeClock
  rw [Nat.mul_comm n 6]
  gcongr
variable {R C N B d:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
variable {b:Fin d→ℕ} {F:Finset (GridCell (Fin R) (Fin N) Z)} {draw:GridDraw Z b}
theorem encoded_source_one_tape (X:ℕ) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F draw)
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d':Fin N) (g k t:ℕ) (hg:0<g) (hk:0<k)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d'.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X)
    (order:∀i,List (Z i)) (costMid:Fin d→ℚ) (costLast:ℚ) (out:List Bool):
    let I:=GridRowColumns G
    let marks:=gridMarks E G
    let mid:=GreedyBox.middleMask order (fun i=>Finset.univ.image (draw i))

    let trial:=checkedCandidate E G (Nat.zero_lt_of_lt a.isLt) B g k t costMid costLast
    let result:=match trial with
      | none=>out
      | some a=>true::FieldParse.wire (Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)++out
    ∃ s:WeightedRawAttempt.Bank→List Bool,∃ z:TapeCfg Alphabet Phase Register,
      ∃ n≤WeightedTrialPrefix.tapeClock (inputP X t mid.length out.length) (priceP X t mid.length),
      TrCfg (cfg none none s) z ∧
      Ticks (TM1.step (tr (machine g k))) n
        (packedTape (inputP X t mid.length out.length) (input R C N B g k t (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks) mid out)) z ∧ s .out=result:=by
  intro I marks mid trial result
  obtain ⟨n,hn,s,ht,hout⟩:=encoded_source X E G y c i j a d' g k t hg hk hy hc hi hj ha hd hR hP hK hRX hCX hNX hX order costMid costLast out
  have hr:0<R:=Nat.zero_lt_of_lt y.isLt
  obtain ⟨hB,hgX,hkX,hV,h1⟩:=WeightedTrialPrefix.scalar_bounds hr hX
  have hInv:=WeightedTrialInventory.price_bound R C N B g k X hRX hCX hNX hB hgX hkX h1
  have hPre:=WeightedTrialPrefix.price_source_bound X I marks y c g k hy hc hR hP hK hRX hCX hNX hX
  have hGreedy:=greedy_mono t mid.length hRX hCX hNX hB
  dsimp only [I,marks] at hPre
  dsimp only [mid] at hGreedy
  have hN:n≤priceP X t mid.length:=by
    apply hn.trans
    dsimp only [priceP]
    dsimp only [mid]
    omega
  have hInventory:=WeightedTrialPrefix.inventory_source_input_bound X g k I marks hr hRX hCX hNX hX
  have hi:Bounded (input R C N B g k t (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks) mid out).stk (inputP X t mid.length out.length):=by
    intro j
    cases j with
    | inventory j=>exact (hInventory j).trans (by unfold inputP;omega)
    | threshold=>change (List.replicate t false).length≤_;rw [List.length_replicate];unfold inputP;omega
    | middle=>change mid.length≤_;unfold inputP;omega
    | out=>change out.length≤_;unfold inputP;omega
    | _=>exact Nat.zero_le _
  obtain ⟨z,q,hq,hrel,hqrun⟩:=ordinary_run g k _ _ n _ _ ht hN hi
  exact ⟨s,z,q,hq,hrel,hqrun,hout⟩
end SharpSparseBases.Algorithm.Binary.WeightedRawAttempt
