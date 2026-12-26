module
public import SharpSparseBases.AlgorithmMachineTwoAllClock

/-! Source-derived polynomial bound on every actual static H2 frame
owner: literal row-major input, old prefix, zero histogram/masks,
arithmetic width words, and actual static raw score fields. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFrameBounds
open Turing CountedStackCompiler
open TwoColumnSource TwoCountJobs TwoTableLoopSource
variable {N R r p:ℕ} {Z:Fin 0→Type}

theorem rank_len (v:Fin p→Fin N):
    (PrefixRankAppend.wire (ranks v)).length≤p*(N+2)+1:=by
  rw [TwoSourceClock.rank_wire_length]
  have h:=TwoSourceClock.sum_le_bound ((ranks v).map fun j=>j+2) (N+2) (by
    intro n hn;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hn;have h:=ranks_mem v j hj;omega)
  simpa [ranks_length] using Nat.add_le_add_right h 1

private theorem flatten_bound (f:List Bool→List Bool) (xs:List (List Bool)) (L:ℕ)
    (h:∀ x∈xs,(f x).length≤L):(xs.flatMap f).length≤xs.length*L:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:=ih (fun x hx=>h x (by simp [hx]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem table_len (T:SolvedTable (Fin R) (Fin r) Z (Fin N)):
    (TwoTableRead.tableWire (TwoTableRead.sourceRows T)).length≤R*(2*(r*(N+2)+1)+3)+1:=by
  have h:=flatten_bound TwoTableRead.rowRecord (TwoTableRead.sourceRows T) (2*(r*(N+2)+1)+3) (by
    intro x hx
    unfold TwoTableRead.sourceRows at hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i,rfl⟩:=hx
    have h:=rank_len (TwoTableJob.row T i)
    unfold TwoTableJob.row at h
    simp [TwoTableRead.rowRecord,CompactRecord.record,FieldPacket.bitField_length]
    omega)
  unfold TwoTableRead.tableWire TwoTableRead.sourceRows at *
  simpa using Nat.add_le_add_right h 1

def srcBound (N r p w:ℕ):ℕ:=p*(N+2)+r*(N+2)+N+r+w+5

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
theorem row_source_bound (pair:Bool) (w:ℕ) (pre:Fin p→Fin N) (x y:Fin r→Fin N) (c:Fin r):
    Bounded (TwoSourceRow.sourceInput pair w pre x y c).stk (srcBound N r p w):=by
  have hp:=rank_len pre
  have hx:=rank_len x
  have hy:=rank_len y
  have hc:=c.isLt
  have hz:(HistogramBump.wire (List.replicate N 0)).length=N:=by simp [TwoSourceClock.counter_wire_length]
  intro j
  unfold srcBound
  cases j with
  | inl j=>cases j with
    | prefixWire=>exact hp.trans (by omega)
    | set j=>cases j <;> simp [TwoSourceRow.sourceInput,TwoSourceRow.owners,PrefixHistogram.input,PrefixHistogram.cfg,PrefixHistogram.owners,HistogramBump.owners,hz] <;> omega
  | inr j=>cases j with
    | inl j=>
      rcases j with ⟨b,j⟩
      cases pair <;> cases b <;> cases j with
      | rank j=>cases j <;> simp [TwoSourceRow.sourceInput,TwoSourceRow.owners,TwoRowMasks.input,TwoRowMasks.owners,RowRankExtract.input,RowRankExtract.cfg,RowRankExtract.owners] <;> omega
      | any j=>cases j with
        | prefixWire=>simp [TwoSourceRow.sourceInput,TwoSourceRow.owners,TwoRowMasks.input,TwoRowMasks.owners,PrefixMask.owners]
        | set j=>cases j <;> simp [TwoSourceRow.sourceInput,TwoSourceRow.owners,TwoRowMasks.input,TwoRowMasks.owners,PrefixMask.owners,MaskRankSet.owners] <;> omega
      | _=>simp [TwoSourceRow.sourceInput,TwoSourceRow.owners,TwoRowMasks.input,TwoRowMasks.owners] <;> omega
    | inr j=>cases j with
      | count j=>cases j <;> simp [TwoSourceRow.sourceInput,TwoSourceRow.owners,TwoSourceRow.ready,TwoColumnRows.input,TwoColumnRows.cfg,TwoColumnRows.owners,HistogramCountWord.owners,TwoColumnRows.countWire,HistogramBump.wire,bits_length] <;> first | omega | (rename_i j;cases j <;> simp [UnaryBinary.owners])
      | kind j=>cases j <;> cases pair <;> simp [TwoSourceRow.sourceInput,TwoSourceRow.owners,TwoSourceRow.ready,TwoColumnRows.input,TwoColumnRows.cfg,TwoColumnRows.owners,TwoColumnRows.masks,TwoKindRead.owners]
      | emit j=>cases j <;> simp [TwoSourceRow.sourceInput,TwoSourceRow.owners,TwoSourceRow.ready,TwoColumnRows.input,TwoColumnRows.cfg,TwoColumnRows.owners,WeightedMonoEmit.owners]
      | out=>simp [TwoSourceRow.sourceInput,TwoSourceRow.owners,TwoSourceRow.ready,TwoColumnRows.input,TwoColumnRows.cfg,TwoColumnRows.owners] <;> omega

theorem ready_bound (w l:ℕ) (fields:Fin 12→List Bool) (out:List Bool) (W:ℕ)
    (hW:w+l+2≤W) (hf:∀ j,(fields j).length≤W) (ho:out.length≤W):
    Bounded (TwoSourceJob.ready w l fields out) W:=by
  intro j
  unfold TwoSourceJob.ready
  by_cases hj:j=TwoSourceJob.packRaw
  · subst j;simp
  · rw [Function.update_of_ne hj]
    cases j with
    | writer j=>cases j with
      | none=>exact ho
      | some j=>
        by_cases h:j=4
        · subst j;simp [TwoJobPack.input,TwoJobPack.owners,TwoJobPack.ready,FieldPacket.owners]
        · simpa [TwoJobPack.input,TwoJobPack.owners,TwoJobPack.ready,FieldPacket.owners,Function.update_of_ne h] using hf j
    | core j=>
      have h:=TwoFactorRows.input_bound w l (TwoFactorRows.rowsWire w []) j
      have he:TwoFactorRows.inputLength w l (TwoFactorRows.rowsWire w [])=w+l+2:=rfl
      rw [he] at h
      exact h.trans hW

theorem raw_source_bound (pair:Bool) (w l:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (x y:Fin R) (c:Fin r) (fields:Fin 12→List Bool) (W:ℕ)
    (hW:srcBound N r p w≤W) (hw:w+l+2≤W) (ht:(TwoTableRead.tableWire (TwoTableRead.sourceRows T)).length≤W)
    (hR:R≤W) (hf:∀ j,(fields j).length≤W):
    Bounded (TwoTableJob.source pair w l T pre x y c fields []).stk W:=by
  have hS:=row_source_bound pair w pre (TwoTableJob.row T x) (TwoTableJob.row T y) c
  have hReady:=ready_bound w l fields [] W hw hf (by simp)
  let q:=(TwoSourceJob.input pair w l pre (TwoTableJob.row T x) (TwoTableJob.row T y) c fields []).stk
  have hq:Bounded q W:=by
    intro j;cases j with
    | inl j=>exact (hS j).trans hW
    | inr j=>exact hReady j
  have hu:Bounded (TwoTableJob.rawJob q) W:=by
    intro j
    unfold TwoTableJob.rawJob TwoTableJob.emptyRows
    by_cases h:j=TwoTableJob.jobPrefix
    · subst j;rw [Function.update_self];simp
    · rw [Function.update_of_ne h]
      by_cases h':j=TwoTableJob.jobRow true
      · subst j;rw [Function.update_self];simp
      · rw [Function.update_of_ne h']
        by_cases h'':j=TwoTableJob.jobRow false
        · subst j;rw [Function.update_self];simp
        · rw [Function.update_of_ne h''];exact hq j
  intro j
  cases j with
  | job j=>exact hu j
  | table=>exact ht
  | «prefix»=>exact (rank_len pre).trans (by unfold srcBound at hW;omega)
  | index b=>cases pair <;> cases b <;> simp [TwoTableJob.source,TwoTableJob.owners,TwoTableJob.rawIndex] <;> have hx:=x.isLt <;> have hy:=y.isLt <;> omega
  | _=>simp [TwoTableJob.source,TwoTableJob.owners]


theorem fields_raw_bound (X B V l k weight:ℕ) (x:Kind N)
    (hN:0<N) (hNX:N≤X) (hBX:B≤X) (hl:l≤B) (hk:k≤B+1) (hV:width N B≤V) (hw:weight<2^V):
    ∀ i,((rawFields B V l k weight x) i).length≤RawScoreLoop.fieldLimit (TwoWidthMajorant.base X+V):=by
  let f:Fin N→ℕ:=fun _=>0
  let j:=job B V l k weight true f x
  have hf:∀ i,f i+l≤B:=by intro i;simpa [f] using hl
  have h:=RawScoreLoop.fields_bound j [1] (TwoWidthMajorant.base X+V)
    (TwoWidthMajorant.job_dims X B V l k weight true f x hNX hBX hl hk)
    (valid_job B V l k weight true f x hN hf hk hV hw)
  intro i
  by_cases hi:i=4
  · subst i;change 0≤_;omega
  · have hfields:=congrFun (fields_exact B V l k weight true f x) i
    change Function.update (rawFields B V l k weight x) 4 _ i=j.fields i at hfields
    rw [Function.update_of_ne hi] at hfields
    rw [hfields];exact h i

def frameSize (X N R r p B V l:ℕ):ℕ:=
  srcBound N r p (width N B)+width N B+l+2+
  (R*(2*(r*(N+2)+1)+3)+1)+R+r+N+
  RawScoreLoop.fieldLimit (TwoWidthMajorant.base X+V)+V+4

set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
theorem branch_bound (pair:Bool) (X B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hBX:B≤X) (hl:l≤B) (hk:k≤B+1) (hV:width N B≤V) (hw:weight<2^V):
    Bounded (TwoTableBoth.branchIn pair B V l k weight T pre hR hr [false]) (frameSize X N R r p B V l):=by
  let W:=frameSize X N R r p B V l
  have hT:=table_len T
  have hP:=rank_len pre
  have hS:srcBound N r p (width N B)≤W:=by unfold W frameSize;omega
  have hw':width N B+l+2≤W:=by unfold W frameSize;omega
  have ht:(TwoTableRead.tableWire (TwoTableRead.sourceRows T)).length≤W:=by unfold W frameSize;omega
  have hR':R≤W:=by unfold W frameSize;omega
  have hf:∀ i,((staticFields (N:=N) pair B V l k weight) i).length≤W:=by
    intro i
    have h:=fields_raw_bound X B V l k weight (dummyKind (N:=N) pair) hN hNX hBX hl hk hV hw i
    change ((staticFields (N:=N) pair B V l k weight) i).length≤_ at h
    exact h.trans (by unfold W frameSize;omega)
  have hRaw:=raw_source_bound pair (width N B) l T pre ⟨0,hR⟩ ⟨0,hR⟩ ⟨0,hr⟩ (staticFields (N:=N) pair B V l k weight) W hS hw' ht hR' hf
  intro j;change (TwoTableBoth.branchIn pair B V l k weight T pre hR hr [false] j).length≤W
  cases j with
  | job j=>
    change (initialJob T pre [false] j).length≤W
    unfold initialJob
    split
    · exact ht
    · split
      · exact hP.trans (by unfold W frameSize srcBound;omega)
      · split <;> simp <;> unfold W frameSize <;> omega
  | template j=>exact hRaw j.val
  | od j=>
    cases j with
    | lo j=>simp [TwoTableBoth.branchIn,TwoTableLoop.owners,LocalOdometer.owners,LocalOdometer.initialState]
    | hi j=>
      have hh:rad pair R r j≤R+r+1:=by fin_cases j <;> cases pair <;> simp [rad] <;> omega
      simp [TwoTableBoth.branchIn,TwoTableLoop.owners,LocalOdometer.owners,LocalOdometer.initialState]
      unfold W frameSize;omega
  | work=>simp [TwoTableBoth.branchIn,TwoTableLoop.owners]

theorem candidate_frame_bound (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hB:B≤X)
    (hf:∀ j,occurrenceCount pre j+l≤B) (hk:k≤B+1):
    let V:=TwoScoreSource.scaleWidth N B R r
    Bounded (TwoTableCandidate.input T k B l pre hR hr).stk (frameSize X N R r p B V l):=by
  intro V
  let U:=2*initialTwoKCount T k B
  let D:=initialTwoJCount T k B
  let W:=frameSize X N R r p B V l
  have hl:l≤B:=by have h:=hf ⟨0,hN⟩;omega
  have hfit:=candidate_fit T k B l pre hR hr hf
  have hv:=TwoScoreSource.scaleWidth_le N B R r
  have h1:=branch_bound false X B V l k U T pre hR hr hN hNX hB hl hk hv hfit.1
  have h2:=branch_bound true X B V l k D T pre hR hr hN hNX hB hl hk hv hfit.2.1
  let g:=(TwoTableBoth.input true B V l k U D T pre hR hr).stk
  have hg:Bounded g W:=by
    intro j;rcases j with ⟨b,j⟩
    cases b
    · change (TwoTableBoth.park true (TwoTableBoth.branchIn false B V l k U T pre hR hr [false]) j).length≤W
      unfold TwoTableBoth.park
      split
      · simp
      · exact h1 j
    · exact h2 j
  have hblank:Bounded (TwoTableCandidate.blank g) W:=by
    intro j;unfold TwoTableCandidate.blank
    by_cases hj:j=TwoTableCandidate.numBank true
    · subst j;rw [Function.update_self];simp
    · rw [Function.update_of_ne hj]
      by_cases hj':j=TwoTableCandidate.numBank false
      · subst j;rw [Function.update_self];simp
      · rw [Function.update_of_ne hj'];exact hg j
  intro j;cases j with
  | gen j=>exact hblank j
  | weight b=>cases b <;> change (bits V _).length≤W <;> rw [bits_length] <;> unfold W frameSize <;> omega
  | saved | scratch=>simp [TwoTableCandidate.input,TwoTableCandidate.owners]
end SharpSparseBases.Algorithm.Binary.TwoFrameBounds
