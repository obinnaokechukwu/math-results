module
public import SharpSparseBases.AlgorithmMachineTwoAllTrialsOne

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoAllTrials
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
variable {N R r:ℕ}
theorem flatten_len (xs:List (List Bool)) (N:ℕ) (h:∀ x∈xs,x.length=N):
    xs.flatten.length=xs.length*N:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    rw [List.flatten_cons,List.length_append,h x (by simp),ih (fun y hy=>h y (by simp [hy]))]
    simp [Nat.succ_mul,Nat.add_comm]
theorem dense_len (I:Fin R→Finset (Fin N)):(DenseRowRead.dense I).length=R*N:=by
  unfold DenseRowRead.dense
  rw [flatten_len _ N]
  · simp
  · intro x hx;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx;exact DenseRowRead.row_length _
theorem marked_len (I:Fin R→Finset (Fin N)) (M:Fin R→Fin N→Finset (Fin r)):
    (DenseRowRead.markedDense I M).length=R*r*N:=dense_len (DenseRowRead.marked I M)
def dataBound (X:ℕ):ℕ:=X*(2*(X*(X+2)+1)+3)+1+X*X+X*X*X
theorem data_bound (X:ℕ) (T:TwoTable R r N) (hN:N≤X) (hR:R≤X) (hr:r≤X):
    (TwoTableRead.tableWire (TwoTableRead.sourceRows T)).length+
      (DenseRowRead.dense (available T)).length+(DenseRowRead.markedDense (available T) (marks T)).length≤dataBound X:=by
  have htab:=TwoFrameBounds.table_len T
  rw [dense_len,marked_len]
  unfold dataBound
  calc _ ≤ (R*(2*(r*(N+2)+1)+3)+1)+R*N+R*r*N:=by omega
       _ ≤ _ := by gcongr
theorem rowPrice_mono (R C N t X:ℕ) (hR:R≤X) (hC:C≤X) (hN:N≤X) (ht:t≤X):
    GreedyRows.polynomial R C N t≤GreedyRows.polynomial X X X X:=by
  unfold GreedyRows.polynomial GreedyRows.headBound RowCoverRow.priceHead RowCoverSite.readPrice
  gcongr

def libraryClockMax (X L:ℕ):ℕ:=
  TwoLibrarySource.clockBound X (TwoWidthMajorant.base X)+
    TwoLibraryFanout.D*(2*(10*(X+TwoWidthMajorant.base X+1)+dataBound X+L)+4)+
    TwoInitializedPrefix.sampleBound X+X*(4*X+6)+GreedyRows.polynomial X X X X+10*X+18+3

def rawClockMax (X L:ℕ):ℕ:=TwoWidthCircuit.clockBound X+libraryClockMax X L+1
def rawInputMax (X L:ℕ):ℕ:=X+3+dataBound X+L
def occupancyMax (X L:ℕ):ℕ:=rawInputMax X L+5*rawClockMax X L
def oneMax (X L:ℕ):ℕ:=1+9*X+8+rawClockMax X L+
    Fintype.card Child*(occupancyMax X L+1)+2*occupancyMax X L+6
theorem raw_clock_le (X L:ℕ) (T:TwoTable R r N) (B t:ℕ) (q:List Bool)
    (hR:0<R) (hr:0<r) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X) (htX:t≤X) (hq:q.length≤L):
    TwoRawWidthAlias.clock X T B t q≤rawClockMax X L:=by
  have hV:=TwoWidthMajorant.scale_le X N B R r hNX hBX hRX hrX
  have hS:=TwoInitializedPrefix.source_clock_le X B T hR hr hNX hRX hrX hBX
  have hD:=data_bound X T hNX hRX hrX
  have hG:=rowPrice_mono R r N t X hRX hrX hNX htX
  have hL:TwoLibraryFanout.wordBound X (TwoScoreSource.scaleWidth N B R r)
      (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) (DenseRowRead.dense (available T))
      (DenseRowRead.markedDense (available T) (marks T)) q ≤
      10*(X+TwoWidthMajorant.base X+1)+dataBound X+L:=by
    unfold TwoLibraryFanout.wordBound
    have hV':10*(X+TwoScoreSource.scaleWidth N B R r+1)≤10*(X+TwoWidthMajorant.base X+1):=by omega
    omega
  have hP:TwoLibrarySource.clockBound X (TwoScoreSource.scaleWidth N B R r)≤
      TwoLibrarySource.clockBound X (TwoWidthMajorant.base X):=by unfold TwoLibrarySource.clockBound;gcongr
  have hF:=Nat.mul_le_mul_left TwoLibraryFanout.D (show 2*TwoLibraryFanout.wordBound X (TwoScoreSource.scaleWidth N B R r)
      (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) (DenseRowRead.dense (available T))
      (DenseRowRead.markedDense (available T) (marks T)) q+4≤2*(10*(X+TwoWidthMajorant.base X+1)+dataBound X+L)+4 from by omega)
  have hB:B*(4*N+6)≤X*(4*X+6):=by gcongr
  unfold TwoRawWidthAlias.clock rawClockMax TwoLibraryFanout.clock libraryClockMax TwoSampleTrialMachine.trialClock
  dsimp only
  omega
theorem one_clock_le (X L:ℕ) (T:TwoTable R r N) (k B t:ℕ) (q:List Bool)
    (hR:0<R) (hr:0<r) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X) (hkX:k≤X) (htX:t≤X) (hq:q.length≤L):
    oneClock X T k B t q≤oneMax X L:=by
  have h:=raw_clock_le X L T B t q hR hr hNX hRX hrX hBX htX hq
  have hi:TwoRawWidthAlias.inputBound X T q≤rawInputMax X L:=by
    have hd:=data_bound X T hNX hRX hrX
    unfold TwoRawWidthAlias.inputBound rawInputMax;omega
  have ho:occupancy X T B t q≤occupancyMax X L:=by unfold occupancy occupancyMax;omega
  have hret:=Nat.mul_le_mul_left (Fintype.card Child) (Nat.add_le_add_right ho 1)
  unfold oneClock oneMax
  omega
end SharpSparseBases.Algorithm.Binary.TwoAllTrials
