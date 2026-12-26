module
public import SharpSparseBases.AlgorithmMachineTwoFrameBounds
public import SharpSparseBases.AlgorithmMachineTwoTableInitial

/-! Actual original source initial J and 2K clock. The physical
source table generates both initial score streams; actual coefficient
machines evaluate all jobs, and the actual binary adder doubles K. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoInitialClock
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 0
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoTableInitial TwoTableLoopSource TwoCountJobs TwoScoreSource RawScoreLoop
variable {N R r:ℕ} {Z:Fin 0→Type}

def initialClock (X B:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)):ℕ:=
  let v:=scaleWidth N B R r
  let W:=TwoFrameBounds.frameSize X N R r 0 B v B
  TwoBothClock.bothClock R r W (TwoBothClock.J X B v B T emptyPrefix)+
    (R*r+R*R*r)*RawScoreLoop.scalarJobPrice (TwoWidthMajorant.base X+v)+11*v+18

theorem actual_initial_bounded (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hB:B≤X) (hk:k≤B+1):
    ∃ t ≤ initialClock X B T,Ticks (TM2.step TwoTableInitial.machine) t (TwoTableInitial.input T k B hR hr) (TwoTableInitial.output T k B hR hr):=by
  let v:=scaleWidth N B R r
  let gI:=(TwoTableBoth.input false B v B k 1 1 T emptyPrefix hR hr).stk
  let gO:=(TwoTableBoth.output false true true B v B k 1 1 T emptyPrefix hR hr).stk
  let js:=initialJGenerated T k B hR hr
  let ks:=initialKGenerated T k B hR hr
  have hf:∀ j,occurrenceCount (emptyPrefix (N:=N)) j+B≤B:=by simp [empty_count]
  let W:=TwoFrameBounds.frameSize X N R r 0 B v B
  have hV0:width N B≤v:=scaleWidth_le N B R r
  have h10:1<2^v:=by
    have hp:=pow_two_ge_succ v
    unfold v scaleWidth at *;omega
  have h1B:=TwoFrameBounds.branch_bound false X B v B k 1 T emptyPrefix hR hr hN hNX hB le_rfl hk hV0 h10
  have h2B:=TwoFrameBounds.branch_bound true X B v B k 1 T emptyPrefix hR hr hN hNX hB le_rfl hk hV0 h10
  have hW:max R r+1≤W:=by unfold W TwoFrameBounds.frameSize;omega
  have hI:Bounded (initialJob T emptyPrefix [false]) W:=fun j=>h1B (.job j)
  have hTmp:∀ side j,((template side B v B k (if side then 1 else 1) T emptyPrefix hR hr) j).length≤W:=by
    intro side j
    cases side
    · exact h1B (.template j)
    · exact h2B (.template j)
  obtain ⟨t,ht,h⟩:=TwoBothClock.both_bounded false true true X B v B k 1 1 T emptyPrefix hR hr hN hNX hB hf hk hV0 h10 h10 W hW hI hTmp
  have hR':Related genLayout Phase.generate (fun _=>.scale (.score false .next))
      (TwoTableBoth.input false B v B k 1 1 T emptyPrefix hR hr) (TwoTableInitial.input T k B hR hr):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (gI j).map id=_;rw [List.map_id]
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next genLayout Phase.generate (fun _=>.scale (.score false .next))
    (TwoTableBoth.machine false true true) TwoTableInitial.machine (fun _=>rfl) h hR'
  have he:u=TwoTableInitial.owners gO (ready v):=by
    funext j;cases j with
    | inl j=>have h:=congrFun huv j;change (u (.inl j)).map id=_ at h;rw [List.map_id] at h;exact h
    | inr j=>exact huf _ (by intro q e;cases e)
  subst u
  have hJ:=initialJ_generated T k B hR hr
  have hK:=initialK_generated T k B hR hr
  have hV:width N B≤v:=scaleWidth_le N B R r
  have h1:1<2^v:=by
    have hp:=pow_two_ge_succ v
    unfold v scaleWidth at *;omega
  have hvalid (b:Bool):∀ j∈generatedJobs b true B v B k 1 T emptyPrefix hR hr,j.Valid [1] ∧ j.accWidth=v:=by
    intro j hj
    refine ⟨generated_valid b true B v B k 1 T emptyPrefix hR hr hN hf hk hV h1 j hj,?_⟩
    rw [generatedJobs,List.mem_reverse,List.mem_ofFn] at hj
    obtain ⟨n,rfl⟩:=hj
    exact accWidth B v B k 1 true _ _ hV
  have H:=actualTwoCounts_bound T B k B (fun _=>0) (by simp)
  change initialTwoJCount T k B≤_ ∧ initialTwoKCount T k B≤_ at H
  have hp:2^(htwoAggregateWidth N B R r+1)<2^v:=by
    apply Nat.pow_lt_pow_right (by decide)
    unfold v scaleWidth htwoCompareWidth htwoWeightWidth;omega
  have hp2:2^(htwoAggregateWidth N B R r+1)=2*2^(htwoAggregateWidth N B R r):=by rw [pow_succ];omega
  have hpos:sumPos [1] js<2^v:=by change sumPos [1] (initialJGenerated T k B hR hr)<_;rw [hJ.1];omega
  have hpair:sumPos [1] ks+sumPos [1] ks<2^v:=by
    change sumPos [1] (initialKGenerated T k B hR hr)+sumPos [1] (initialKGenerated T k B hR hr)<_;rw [hK.1];omega
  obtain ⟨n,hn,hS⟩:=TwoInitialScale.encoded_scale v js ks (hvalid false) (hvalid true) hpos hpair hJ.2 hK.2
  have hstream (b:Bool):gO (b,TwoTableBoth.outputBank)=
      (if b then ks else js).flatMap RawScoreLoop.Job.wire++[false]:=by
    cases b
    · exact TwoTableBoth.separate_first_stream true true B v B k 1 1 T emptyPrefix hR hr
    · exact TwoTableBoth.separate_pair_stream true true B v B k 1 1 T emptyPrefix hR hr
  have hRS:Related scaleLayout Phase.scale (fun _=>.done) (TwoInitialScale.input v js ks)
      ⟨some (.scale (.score false .next)),none,TwoTableInitial.owners gO (ready v)⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext q
    change ((TwoTableInitial.owners gO (ready v) (scaleSlot q))).map id=_
    rw [List.map_id]
    cases hq:sideOf q with
    | none=>simpa [scaleSlot,TwoTableInitial.owners,hq] using ready_exact v js ks q hq
    | some b=>
      have h:=side_inj hq;subst q
      rw [scaleSlot,side_exact,TwoTableInitial.owners,hstream]
      cases b <;> rfl
  have hSJ:sumPos [1] js=initialTwoJCount T k B:=hJ.1
  have hSK:sumPos [1] ks=initialTwoKCount T k B:=hK.1
  rw [hSJ,hSK] at hS
  obtain ⟨z,hz,hzv,hzf⟩:=halt_to_next scaleLayout Phase.scale (fun _=>.done)
    TwoInitialScale.machine TwoTableInitial.machine (fun _=>rfl) hS hRS
  let sO:=(TwoInitialScale.output v (initialTwoJCount T k B) (initialTwoKCount T k B)).stk
  have hget(q:TwoInitialScale.Bank):z (scaleSlot q)=sO q:=by
    have h:=congrFun hzv q;change (z (scaleSlot q)).map id=_ at h;rw [List.map_id] at h;exact h
  have he:z=TwoTableInitial.owners (retired gO) sO:=by
    funext q
    cases q with
    | inl q=>
      rcases q with ⟨b,j⟩
      by_cases hj:j=TwoTableBoth.outputBank
      · subst j;have h:=hget (streamOwner b);rw [scaleSlot,side_exact] at h
        rw [TwoTableInitial.owners,retired,ite_eq_left rfl]
        cases b <;> exact h
      · have h:=hzf (.inl (b,j)) (by
          intro k e;change Sum.inl (b,j)=scaleSlot k at e
          unfold scaleSlot at e;cases h:sideOf k <;> rw [h] at e
          · cases e
          · exact hj (congrArg Prod.snd (Sum.inl.inj e)))
        rw [h];simp [TwoTableInitial.owners,retired,hj]
    | inr q=>
      cases hq:sideOf q with
      | none=>have h:=hget q;rw [scaleSlot,hq] at h;exact h
      | some b=>
        have h:=hzf (.inr q) (by
          intro k e;change Sum.inr q=scaleSlot k at e
          unfold scaleSlot at e;cases h:sideOf k <;> rw [h] at e
          · have e':q=k:=Sum.inr.inj e;subst k;rw [hq] at h;contradiction
          · cases e)
        rw [h]
        have h:=side_inj hq;subst q
        cases b <;> rfl
  subst z
  have hD (b:Bool):∀ j∈generatedJobs b true B v B k 1 T emptyPrefix hR hr,
      j.DimBounds [1] (TwoWidthMajorant.base X+v) ∧ j.Valid [1]:=by
    intro j hj
    have hv: j.Valid [1]:=(hvalid b j hj).1
    refine ⟨?_,hv⟩
    rw [generatedJobs,List.mem_reverse,List.mem_ofFn] at hj
    obtain ⟨n,rfl⟩:=hj
    exact TwoWidthMajorant.job_dims X B v B k 1 true _ _ hNX hB le_rfl hk
  have hPJ:=uniform_price [1] js (TwoWidthMajorant.base X+v) (hD false)
  have hPK:=uniform_price [1] ks (TwoWidthMajorant.base X+v) (hD true)
  have hjlen:js.length=R*r:=by simp [js,initialJGenerated,generatedJobs,count_first hR hr]
  have hklen:ks.length=R*R*r:=by simp [ks,initialKGenerated,generatedJobs,count_pair hR hr]
  rw [hjlen] at hPJ
  rw [hklen] at hPK
  refine ⟨t+n+1,?_,ticks_join (ticks_join hu hz) (ticks_one rfl)⟩
  change t≤TwoBothClock.bothClock R r W (TwoBothClock.J X B v B T emptyPrefix) at ht
  unfold initialClock
  change t+n+1≤TwoBothClock.bothClock R r W (TwoBothClock.J X B v B T emptyPrefix)+
    (R*r+R*R*r)*RawScoreLoop.scalarJobPrice (TwoWidthMajorant.base X+v)+11*v+18
  rw [Nat.add_mul]
  omega
end SharpSparseBases.Algorithm.Binary.TwoInitialClock
