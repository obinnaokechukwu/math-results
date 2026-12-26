module
public import SharpSparseBases.AlgorithmMachineTwoOriginalPivotWidth
public import SharpSparseBases.AlgorithmMachineTwoDirectOuterStages
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundRefreshData
/-! This is a physical ownership map, not an intermediate-data generator.
Each source word is already computed by the raw original preparation. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRawDataAlias
open SharpSparseBases.Algorithm TwoSampleRowSource TwoDirectFeedback
abbrev H:=TwoDirectRoundHost.Bank
abbrev P:=TwoOriginalPivotWidth.Bank
local instance :DecidableEq H:=TwoDirectRoundHost.bankEq
def seedKey (k:TwoDirectSeed.Bank):P:=.ready (.setup (.seed k))
def frontKey (k:TwoOriginalFront.Bank):P:=.ready (.setup (.data (.front k)))
def feedbackKey (k:TwoFeedbackStatic.Bank):P:=.ready (.feedback k)
def residualKey:P:=.ready (.setup (.data (.res TwoResidualPrepare.residual)))
def hostStatic (f:TrialEvaluate.Field):H:=.inl (.inner (.list (.child (.static f))))
def dataPairs : List (H×P):=[
  (.inl (TwoDirectRoundHost.currentKey false),seedKey .current),
  (.inl (TwoDirectRoundHost.residualKey false),residualKey),
  (hostStatic .D,feedbackKey .D),
  (hostStatic .weights,feedbackKey .weights),
  (hostStatic .zeroNum,feedbackKey .zeroNum),
  (hostStatic .zeroCount,feedbackKey .zeroCount),
  (hostStatic .incidence,frontKey TwoOriginalFront.requests),
  (.inr (.inl (.inl .originalM)),frontKey TwoOriginalFront.marks),
  (.inr (.inl (.inl .dim)),.ready TwoOriginalReady.NKey),
  (.inr (.inr TwoCompletionLedger.best),seedKey .best),
  (.inr (.inr TwoCompletionLedger.valid),seedKey .valid)]
noncomputable def dataRoute (j:H):Option P:=(dataPairs.find? (fun p=>decide (p.1=j))).map Prod.snd
theorem route_mem {j:H} {k:P} (h:dataRoute j=some k):(j,k)∈dataPairs:=by
  unfold dataRoute at h
  cases e:dataPairs.find? (fun p=>decide (p.1=j)) with
  | none=>simp [e] at h
  | some p=>
    have hp:=List.mem_of_find?_eq_some e
    have hh: p.1=j:=by simpa using (List.find?_eq_some_iff_append.mp e).1
    have hk:p.2=k:=by simpa [e] using h
    rwa [←hh,←hk,Prod.eta]
theorem route_complete {j:H} {k:P} (h:(j,k)∈dataPairs):dataRoute j=some k:=by
  simp only [dataPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
theorem pairs_nodup : (dataPairs.map Prod.snd).Nodup:=by decide
theorem route_inj {i j:H} {k:P} (hi:dataRoute i=some k) (hj:dataRoute j=some k):i=j:=by
  have h1:=route_mem hi
  have h2:=route_mem hj
  have hGen:∀(l:List (H×P)),(l.map Prod.snd).Nodup→∀(a b:H)(c:P),(a,c)∈l→(b,c)∈l→a=b:=by
    intro l
    induction l with
    | nil=>simp
    | cons p ps ih=>
      intro hn a b c ha hb
      simp only [List.map_cons,List.nodup_cons] at hn
      simp only [List.mem_cons] at ha hb
      rcases ha with ha|ha <;> rcases hb with hb|hb
      · exact congrArg Prod.fst (ha.trans hb.symm)
      · have e:c=p.2:=congrArg Prod.snd ha
        exact False.elim (hn.1 (List.mem_map.mpr ⟨(b,c),hb,e⟩))
      · have e:c=p.2:=congrArg Prod.snd hb
        exact False.elim (hn.1 (List.mem_map.mpr ⟨(a,c),ha,e⟩))
      · exact ih hn.2 a b c ha hb
  exact hGen dataPairs pairs_nodup i j k h1 h2
theorem dataRoute_inj {i j:H} {k:P} (hi:dataRoute i=some k) (hj:dataRoute j=some k):i=j:=route_inj hi hj
theorem route_keep {j:H} {k:P} (h:dataRoute j=some k):TwoDirectRoundRefresh.keep j=true:=by
  have hp:=route_mem h
  have hh:∀p∈dataPairs,TwoDirectRoundRefresh.keep p.1=true:=by decide
  exact hh _ hp
theorem route_none {j:H} (h:TwoDirectRoundRefresh.keep j=false):dataRoute j=none:=by
  cases e:dataRoute j with
  | none=>rfl
  | some k=>have hh:=route_keep e;rw [h] at hh;contradiction
theorem route_disjoint {j:H} {k:P} (h:dataRoute j=some k):
    k≠.ready TwoOriginalReady.xKey ∧ k≠TwoOriginalPivotWidth.pivotKey ∧
      k≠seedKey .fuel ∧ k≠seedKey .row ∧ k≠seedKey .col:=by
  have hAll:∀ p∈dataPairs,p.2≠.ready TwoOriginalReady.xKey ∧ p.2≠TwoOriginalPivotWidth.pivotKey ∧
      p.2≠seedKey .fuel ∧ p.2≠seedKey .row ∧ p.2≠seedKey .col:=by decide
  exact hAll _ (route_mem h)
theorem empty_row (N:ℕ):
    Recount.sourceRow (order N) (emptyGridBox:TwoBox N N)=List.replicate (2*N) false:=by
  unfold Recount.sourceRow
  have h:(order N).map (Recount.labelHit (emptyGridBox:TwoBox N N))=
      (order N).map (Function.const _ false):=by
    apply List.map_congr_left;intro a _
    cases a with
    | inl x=>simp [Recount.labelHit,emptyGridBox]
    | inr a=>cases a with
      | inl i=>simp [Recount.labelHit,emptyGridBox]
      | inr y=>simp [Recount.labelHit,emptyGridBox]
  rw [h,List.map_const,order_length]
theorem full_mask (C:ℕ):Bitmap.mask (Finset.univ:Finset (Fin C))=List.replicate C true:=by
  simp [Bitmap.mask,List.ofFn_const]
theorem single_mask {N:ℕ} (x:Fin N):
    (List.replicate N false).set x.val true=Bitmap.mask ({x}:Finset (Fin N)):=by
  apply List.ext_getElem
  · simp [Bitmap.mask]
  · intro i h1 h2
    unfold Bitmap.mask at h2 ⊢
    rw [List.getElem_set,List.getElem_ofFn]
    split
    · rename_i he
      have hh:(⟨i,by simpa using h2⟩:Fin N)=x:=Fin.ext he.symm
      simp [hh]
    · rename_i he
      rw [List.getElem_replicate]
      have hh:(⟨i,by simpa using h2⟩:Fin N)≠x:=by intro h;exact he (congrArg Fin.val h).symm
      simp [hh]
def rawWords {N C:ℕ} (T:TwoTable N C N) (x:Fin N):P→List Bool:=
  let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
  let M:=DenseRowRead.markedDense (available T) (marks T)
  let req:=Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder PivotAttemptCycle.twoOrder) (PivotAttemptCycle.directIncidence T))
  let M':=DenseRowRead.markedDense (available (relabelTwo T Finset.univ)) (marks (relabelTwo T Finset.univ))
  let I:=DenseRowRead.dense (available T)
  (TwoOriginalPivotWidth.output tab N C x.val M req M' I).stk
def hostWords {N C:ℕ} (T:TwoTable N C N) (x:Fin N):H→List Bool:=
  (TwoDirectRoundHost.input false T Finset.univ x (TwoPivotWidthSource.width N C) emptyGridBox emptyGridBox false).stk
theorem data_exact {N C:ℕ} (T:TwoTable N C N) (x:Fin N) {j:H} {k:P} (h:dataRoute j=some k):
    rawWords T x k=hostWords T x j:=by
  have h0:=route_mem h
  simp only [dataPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h0
  rcases h0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change List.replicate (2*N) false=Recount.sourceRow (order N) emptyGridBox
    exact (empty_row N).symm
  · change List.replicate C true=Bitmap.mask (Finset.univ:Finset (Fin C))
    exact (full_mask C).symm
  · rfl
  · change WeightScan.rawWeights (TwoOriginalReady.width N C) (List.replicate (2*N) 1)=
      WeightScan.rawWeights (2*width N C+1) ((order N).map fun _=>1)
    rw [show ((order N).map fun _=>1)=List.replicate (2*N) 1 by rw [show (fun _ : Recount.Label N N TwoZ=>1)=Function.const _ 1 from rfl,List.map_const,order_length]]
    rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change List.replicate (2*N) false=Recount.sourceRow (order N) emptyGridBox
    exact (empty_row N).symm
  · rfl
theorem terminal_fuel {N C:ℕ} (T:TwoTable N C N) (x:Fin N):
    rawWords T x (seedKey .fuel)=List.replicate C false ∧
      rawWords T x (seedKey .row)=TwoDirectOuter.terminalSeedRow x ∧
      rawWords T x (seedKey .col)=TwoDirectOuter.terminalSeedCol N:=by
  refine ⟨rfl,?_,?_⟩
  · exact single_mask x
  · change List.replicate N false=Bitmap.mask (∅:Finset (Fin N))
    simp [Bitmap.mask,List.ofFn_const]
theorem raw_dimensions {N C:ℕ} (T:TwoTable N C N) (x:Fin N):
    rawWords T x (.ready TwoOriginalReady.NKey)=List.replicate N false ∧
      rawWords T x (.ready TwoOriginalReady.CKey)=List.replicate C false ∧
      rawWords T x (.ready TwoOriginalReady.xKey)=List.replicate x.val false ∧
      rawWords T x (.ready TwoOriginalReady.widthKey)=List.replicate (2*width N C+1) false ∧
      rawWords T x TwoOriginalPivotWidth.pivotKey=List.replicate (TwoPivotWidthSource.width N C) false:=by
  exact ⟨rfl,rfl,rfl,rfl,TwoPivotWidthSource.output_width N C⟩
end SharpSparseBases.Algorithm.Binary.TwoDirectRawDataAlias
