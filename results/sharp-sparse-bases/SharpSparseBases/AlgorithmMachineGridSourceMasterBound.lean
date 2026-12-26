module
public import SharpSparseBases.AlgorithmMachineGridSourceMasterRestored
public import SharpSparseBases.AlgorithmMachineGridSourceMasterTape
import Mathlib.Tactic
import Mathlib.Data.List.Flatten

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSourceMaster
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker GridDynamicOwners GridJobs GridLocalPlan GridOnline GridSharedScore GridJobIteration LocalOdometer
open CountedTapeShuttle (TapeCfg)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem stage_get (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (i:Fin (d+2)) (j:Fin (cap b R N a i)):
    (stageJobs hr hw hc i)[j.val]'(by rw [stage_length];exact j.isLt)=stageJob hr hw hc i j:=by
  induction i using Fin.cases with
  | zero=>simp only [stageJobs,Fin.cases_zero,stageJob_raw,rawJobs,List.getElem_ofFn];rfl
  | succ i=>induction i using Fin.cases with
    | zero=>simp only [stageJobs,Fin.cases_succ,Fin.cases_zero,stageJob_within,withinJobs,List.getElem_ofFn];rfl
    | succ i=>simp only [stageJobs,Fin.cases_succ,stageJob_cross,crossJobs,List.getElem_ofFn];rfl
theorem stage_prefix_length (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (i:Fin (d+2)):
    (((List.ofFn (stageJobs hr hw hc)).take i.val).flatten).length+(stageJobs hr hw hc i).length≤(allJobs b R N a hr hw hc).length:=by
  have ht:=List.take_succ_eq_append_getElem (l:=List.ofFn (stageJobs hr hw hc)) (i:=i.val) (by simp only [List.length_ofFn];exact i.isLt)
  have h:=congrArg (fun x=>(List.flatten x).length) ht
  simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append,List.getElem_ofFn] at h
  rw [←h,←stage_flatten hr hw hc]
  exact List.Sublist.length_le ((List.take_sublist _ _).flatten)
omit [∀i,Fintype (Z i)] in
theorem stage_fit (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT p c U w:ℕ) (hU:0<U) (hw:U^(2*(a+1)*d)<2^w) (hs:∀s,(S s).card≤U)
    (hB:B≤2^c) (hRT:RT≤2^c) (hp:∀s,(S s).card≤2^p)
    (hr:∀i,0<blockRadix b R N 1 1 i) (hwr:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i)
    (hwidth:scoreWidth (allJobs b R N a hr hwr hc).length (p*(2*(a+1)*d)+c)≤w)
    (i:Fin (d+2)) (j:Fin (cap b R N a i)):
    CycleFits F S base (stageJob hr hwr hc i j) B RT w
      (stagePartial F S base B RT hr hwr hc i (prefixState F S base B RT hr hwr hc i.val) j.val):=by
  have hj:j.val<(stageJobs hr hwr hc i).length:=by rw [stage_length];exact j.isLt
  have H:=cycleFits_append_prefix F S base B RT p c U w hU hw hs hB hRT hp
    (((List.ofFn (stageJobs hr hwr hc)).take i.val).flatten) (stageJobs hr hwr hc i)
    _ (stage_prefix_length hr hwr hc i) j.val hj hwidth
  rw [stage_get hr hwr hc i j] at H
  exact H
theorem stage_price_bound (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (i:Fin (d+2)) (j:Fin (cap b R N a i))
    (U w:ℕ) (hsize:∀i,sizes i≤U) (hslots:∀i,b i≤U):
    cyclePrice (stageJob hr hw hc i j) S alphabet base (stageM d a i) U (frameP d U w) w+geometryCost d a U w i≤stageCycleP d a U w i:=by
  induction i using Fin.cases with
  | zero=>
    rw [stageJob_raw]
    let q:Job (Fin R) (Fin N) b a:=.inl (rawCursor b R N hr j)
    have H:=cycle_price_bound q S alphabet base (1+1*(d+1)) U (frameP d U w) w hsize hslots
    change cyclePrice q S alphabet base (1+1*(d+1)) U (frameP d U w) w≤cycleP d a 1 (pairCard 1 d) (1+1*(d+1)) U (frameP d U w) w at H
    change cyclePrice q S alphabet base (1+1*(d+1)) U (frameP d U w) w+0≤cycleP d a 1 (pairCard 1 d) (1+1*(d+1)) U (frameP d U w) w
    simpa only [Nat.add_zero] using H
  | succ i=>induction i using Fin.cases with
    | zero=>
      rw [stageJob_within]
      let q:Job (Fin R) (Fin N) b a:=.inr (.inl (withinCursor b R N hw j))
      have H:=cycle_price_bound q S alphabet base (1+2*(d+1)) U (frameP d U w) w hsize hslots
      change cyclePrice q S alphabet base (1+2*(d+1)) U (frameP d U w) w≤cycleP d a 2 (pairCard 2 d) (1+2*(d+1)) U (frameP d U w) w at H
      change cyclePrice q S alphabet base (1+2*(d+1)) U (frameP d U w) w+(d*(8*U+12)+4*U+10)≤cycleP d a 2 (pairCard 2 d) (1+2*(d+1)) U (frameP d U w) w+d*(8*U+12)+4*U+10
      omega
    | succ i=>
      rw [stageJob_cross]
      let z:=crossCursor b R N a hc j
      let q:Job (Fin R) (Fin N) b a:=.inr (.inr (z.1,z.2.1,i,z.2.2))
      have H:=cycle_price_bound q S alphabet base (2+a*(d+(d+1))) U (frameP d U w) w hsize hslots
      change cyclePrice q S alphabet base (2+a*(d+(d+1))) U (frameP d U w) w≤cycleP d a (a*2) (pairCard (a*2) d) (2+a*(d+(d+1))) U (frameP d U w) w at H
      change cyclePrice q S alphabet base (2+a*(d+(d+1))) U (frameP d U w) w+(Fintype.card (allDistinctPair (a*2))*(4*U+5)+4*U+2*w+13)≤cycleP d a (a*2) (pairCard (a*2) d) (2+a*(d+(d+1))) U (frameP d U w) w+Fintype.card (allDistinctPair (a*2))*(4*U+5)+4*U+2*w+13
      omega

def restoredClockP (d a U w:ℕ):ℕ:=(d+2)*((U^(1+1*(d+1))+U^(1+2*(d+1))+U^(2+a*(d+(d+1)))) * stageP d a U w+1)
theorem encoded_all_score_bounded (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i)
    (ha:0<a) (U w B RT p c:ℕ)
    (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hR:R≤U) (hN:N≤U)
    (hrad:∀i j,stageRadix b R N a i j≤U) (hwidth:U^(2*(a+1)*d)<2^w)
    (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hs:∀s,(S s).card≤U) (hBc:B≤2^c) (hRTc:RT≤2^c) (hp:∀s,(S s).card≤2^p)
    (hscore:scoreWidth (allJobs b R N a hr hw hc).length (p*(2*(a+1)*d)+c)≤w):
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let support:=GridSupportLookup.supportCodes S alphabet base
    let parity:=prefixParity (cap b R N a) (d+2)
    let t:=prefixState F S base B RT hr hw hc (d+2)
    ∃ k≤restoredClockP d a U w,
      Ticks (TM2.step (machine d a ha)) k
        (GridSharedMaster.cfg (.run ⟨0,by omega⟩ false (starts d a 0)) none (initialWords b R N a w B RT rad data support))
        (GridSharedMaster.cfg (.done parity) none (GridSharedMaster.initial (sharedWords w B RT t rad data support parity) (localInitial b R N a w B RT rad data support))):=by
  intro rad data support parity t
  let V:=frameP d U w
  have hUV:U≤V:=by unfold V frameP;omega
  have hwV:w≤V:=by unfold V frameP;omega
  have hdV:data.length≤V:=(source_data_bound F alphabet U hsize hR hN).trans (by unfold V frameP;omega)
  have hsV:∀i,(UnaryRecordLookup.wire (support i)).length≤V:=by
    intro i;exact (support_wire_bound S alphabet base i U hsize hslots).trans (by unfold V frameP;omega)
  have hcap:∀i,0<cap b R N a i:=fun i=>Nat.zero_lt_of_lt (rank_lt_capacity (initialState (stageRadix b R N a i)))
  have hframe:∀i (j:Fin (cap b R N a i)) k,
      (cycleFrame F S alphabet base (stageJob hr hw hc i j) h
        (fun l=>((LocalOdometer.iterate (LocalOdometer.initialState (stageRadix b R N a i)) j.val).1 l).length)
        w B RT (stagePartial F S base B RT hr hw hc i (prefixState F S base B RT hr hw hc i.val) j.val) (.inl k)).length≤V:=by
    intro i j
    let r:=stageRadix b R N a i
    let src:=fun l=>((iterate (initialState r) j.val).1 l).length
    have hsrc:∀l,src l≤U:=by
      intro l
      have e:=iterate_radix (initialState r) j.val l
      rw [initial_radix _ (stage_pos hr hw hc i)] at e
      unfold LocalOdometer.radix at e
      have hu:=hrad i l
      change ((iterate (initialState r) j.val).1 l).length≤U
      omega
    exact source_output_bound F S alphabet base (stageJob hr hw hc i j) h src w B RT U V _ hU hUV hwV hsize hslots hR hN hsrc hdV hsV
  -- The restored master accepts a common cycle bound, so choose a
  -- uniform product-of-maxima clock rather than assuming equal stage capacities.
  let W:=stageP d a U w
  let C:=(U^(1+1*(d+1))+U^(1+2*(d+1))+U^(2+a*(d+(d+1))))*W
  have hW:∀i,stageCycleP d a U w i≤W:=by
    intro i
    have hp:=stage_cap_price b R N a U w i (stage_pos hr hw hc i) (hrad i)
    have hh:=Nat.mul_le_mul_right (stageCycleP d a U w i) (show 1≤cap b R N a i from hcap i)
    unfold W
    omega
  have hC:∀i,cap b R N a i*W≤C:=by
    intro i
    apply Nat.mul_le_mul_right
    have hh:=odometer_capacity_bound _ (stage_pos hr hw hc i) U (hrad i)
    apply hh.trans
    induction i using Fin.cases with
    | zero=>change U^(1+1*(d+1))≤_;omega
    | succ i=>induction i using Fin.cases with
      | zero=>change U^(1+2*(d+1))≤_;omega
      | succ i=>change U^(2+a*(d+(d+1)))≤_;omega
  have hprice:∀i (j:Fin (cap b R N a i)),cyclePrice (stageJob hr hw hc i j) S alphabet base (stageM d a i) U V w+geometryCost d a U w i≤W:=
    fun i j=>(stage_price_bound S alphabet base hr hw hc i j U w hsize hslots).trans (hW i)
  obtain ⟨n,hn,ht⟩:=encoded_all_score_restored F S alphabet base h hr hw hc ha U V w B RT W C hU hsize hspos hslots hR hN hrad hwidth hB hRT h1 hcap hC
    (stage_fit F S base B RT p c U w hU hwidth hs hBc hRTc hp hr hw hc hscore) hframe hprice
  exact ⟨n,hn,ht⟩
theorem encoded_all_score_one_tape (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i)
    (ha:0<a) (U w B RT p c:ℕ)
    (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hR:R≤U) (hN:N≤U)
    (hrad:∀i j,stageRadix b R N a i j≤U) (hwidth:U^(2*(a+1)*d)<2^w)
    (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hs:∀s,(S s).card≤U) (hBc:B≤2^c) (hRTc:RT≤2^c) (hp:∀s,(S s).card≤2^p)
    (hscore:scoreWidth (allJobs b R N a hr hw hc).length (p*(2*(a+1)*d)+c)≤w):
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let support:=GridSupportLookup.supportCodes S alphabet base
    let parity:=prefixParity (cap b R N a) (d+2)
    let t:=prefixState F S base B RT hr hw hc (d+2)

    let ini:=GridSharedMaster.cfg (.run ⟨0,by omega⟩ false (starts d a 0)) none (initialWords b R N a w B RT rad data support)
    let fin:=GridSharedMaster.initial (sharedWords w B RT t rad data support parity) (localInitial b R N a w B RT rad data support)
    ∃ z:TapeCfg Alphabet (Phase d a) Reg,∃ n≤tapeClock (frameP d U w) (restoredClockP d a U w+1),
      TrCfg (⟨none,none,fin⟩:Cfg d a) z ∧ Ticks (TM1.step (tr (machine d a ha))) n (packedTape (frameP d U w) ini) z:=by
  intro rad data support parity t ini fin
  obtain ⟨n,hn,ht⟩:=encoded_all_score_bounded F S alphabet base h hr hw hc ha U w B RT p c hU hsize hspos hslots hR hN hrad hwidth hB hRT h1 hs hBc hRTc hp hscore
  have hd:TM2.step (machine d a ha) (GridSharedMaster.cfg (.done parity) none fin)=some (⟨none,none,fin⟩:Cfg d a):=by rfl
  have hrun:=ticks_join ht (ticks_one hd)
  let V:=frameP d U w
  have hUV:U≤V:=by unfold V frameP;omega
  have hwV:w≤V:=by unfold V frameP;omega
  have hdV:data.length≤V:=(source_data_bound F alphabet U hsize hR hN).trans (by unfold V frameP;omega)
  have hsV:∀i,(UnaryRecordLookup.wire (support i)).length≤V:=by
    intro i;exact (support_wire_bound S alphabet base i U hsize hslots).trans (by unfold V frameP;omega)
  have hradV:∀i,rad i≤V:=fun i=>(GridLocalPlan.rad_bound U hR hN hsize i).trans hUV
  have hinit:Bounded ini.stk V:=by
    unfold ini initialWords
    apply initial_bound
    · exact shared_bound w B RT zero rad data support false V hwV hradV hdV hsV
    · intro i k
      unfold localInitial
      split
      · exact stage_frame_bound b R N a i w B RT zero rad data support 0 V (stage_pos hr hw hc i) (fun j=>(hrad i j).trans hUV) hwV hdV hsV hradV k
      · simp
  exact ordinary_run ha _ _ _ V _ hrun (by omega) hinit
end SharpSparseBases.Algorithm.Binary.GridSourceMaster
