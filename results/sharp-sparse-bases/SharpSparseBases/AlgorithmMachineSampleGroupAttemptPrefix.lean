module
public import SharpSparseBases.AlgorithmMachineSampleGroupAttemptSourceData
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
noncomputable section
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def stageBudget (d W numP groupP:ℕ):ℕ:=
  SampleClassPark.priceP d W+1+(3*W+4+1+W*(W+2)+2+1+W+3)+
  (Fintype.card (SampleShapeWords.Field d)*(2*W+3)+1)+(5*W+4*W+12)+numP+1+groupP

set_option maxHeartbeats 1500000 in
theorem encoded_prefix (Lims:GridCandidateMaster.Limits b z R N (a d)) (rz:∀i,Z i≃Fin (z i)) (seed:∀i,Z i)
    (hR:0<R) (hN:0<N) (hC:0<C)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈inc c↔x∈E c) (remaining:Finset (Fin C)) (hr0:remaining.Nonempty)
    (globalN A v m S W numP groupP:ℕ)
    (hA:0<A) (hg0:0<globalN) (hm:m≤S) (hrm:remaining.card≤m)
    (hbr:∀i,b i≤remaining.card) (hb:∀i,0<b i)
    (hg:globalN≤m^(2*(d+2))) (hRg:R≤globalN) (hw:GridJobs.gridRawWord d (GridPrep.sampleA d) S≤Lims.w)
    (hw0:0<Lims.w) (hfit:C<2^Lims.w)
    (hrad:∀i,0<LocalGridLookup.rad d R N z i)
    (hradW:∀i,LocalGridLookup.rad d R N z i≤W) (hbW:∀i,LocalGridLookup.rad d R N b i≤W)
    (hRW:R≤W) (hNW:N≤W) (hCW:C≤W) (hrW:remaining.card≤W) (hvW:v≤W) (hwW:Lims.w≤W)
    (hWire:(Recount.recountWire (rawRequests rz inc)).length≤W)
    (hWire':(Recount.recountWire (rawRequests rz (PivotRestrictRequests.restrictIncidence inc remaining))).length≤W)
    (hQuota:WeightedGroup.quota b remaining.card A v≤W)
    (hB:Lims.B=GridPrep.sampleB b remaining.card globalN)
    (hRT:Lims.RT=GridPrep.sampleRT b R remaining.card)
    (hNum:2^v≤remaining.card→
      GridNumericGuard.price Lims.w globalN R remaining.card A v b
        (GridNumericGuard.scalarU remaining.card A v) (GridNumericGuard.scalarU remaining.card A v)≤numP)
    (hGroup:WeightedGroupProvision.priceP d (a d) (WeightedGroup.inputP d Lims.U Lims.w W 0)
          (WeightedGroup.clockP d (a d) Lims.U Lims.w W (d*W))≤groupP)
    (costMid:Fin d→ℚ) (costLast:ℚ) (acc:List (List Bool)):
    let D:=sourceData Lims rz inc remaining globalN A v
    let order:=fun i=>List.ofFn (rz i).symm
    let old:=TrialList.queueWire acc
    let masks:=(sampledLengthsTrial order (fun i x=>List.mem_ofFn.mpr ⟨rz i x,by simp⟩) seed E globalN A v remaining b hN costMid costLast).map
      (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)
    ∃ n≤stageBudget d W numP groupP,∃ s:Bank d→List Bool,
      Ticks (TM2.step (machine d)) n (input D.src old) ⟨some (clearStart d),none,s⟩ ∧
      (∀j,s (.source j)=D.src j) ∧ s .queue=TrialList.queueWire (masks.reverse++acc):=by
  intro D order old masks
  let F:=dyadicClass (restrictRemaining E remaining) v
  let labelsList:=(List.ofFn (labels rz (R:=R) (N:=N))).flatten
  let incR:=PivotRestrictRequests.restrictIncidence inc remaining
  let inc':=Recount.recountWire (rawRequests rz incR)
  have hr:0<remaining.card:=Finset.card_pos.mpr hr0
  have hres:D.req.length=D.res.length:=by simp [D,sourceData,rawRequests,Recount.sourceRequests,Bitmap.mask]
  have hreq:D.req.length≤W:=by simpa [D,sourceData,rawRequests,Recount.sourceRequests] using hCW
  have hresW:D.res.length≤W:=by simpa [D,sourceData,Bitmap.mask] using hCW
  have hfit':D.res.length<2^D.w:=by simpa [D,sourceData,Bitmap.mask] using hfit
  obtain ⟨n,hn,hCls⟩:=class_run D.rad D.b D.w D.globalN D.A D.v D.C D.r D.req D.res old W
    hrad hradW (source_address_valid rz inc) hres hw0 hfit'
  have hCP:=SampleClassPark.price_bound (reverseRad D.rad) (fun i=>hrad i.rev) W D.w D.v (fun i=>hradW i.rev)
    hwW hvW D.req D.res hreq hWire hresW
  have hCls':Ticks (TM2.step (machine d)) n (input D.src old) ⟨some .classGuard,none,s1 D old⟩:=hCls
  have hflag:s1 D old (.classPart .flag)=[decide F.Nonempty]:=by
    change clsState D.src old D.rad D.w D.v D.req D.res (.classPart .flag) = _
    rw [class_flag]
    exact congrArg (fun x=>[x]) (class_flag_exact rz E inc remaining v hinc hrad)
  by_cases hF:F=∅
  · have hf:s1 D old (.classPart .flag)=[false]:=by rw [hflag,hF];rfl
    have hSkip:=WeightedGroup.skip_group (b:=b) order (fun i x=>List.mem_ofFn.mpr ⟨rz i x,by simp⟩)
      seed E remaining globalN A v hN costMid costLast (Or.inl hF)
    have hM:masks=[]:=by unfold masks;rw [hSkip];rfl
    refine ⟨n+1,?_,s1 D old,ticks_join hCls' (class_guard_false _ hf),s1_src D old,?_⟩
    · unfold stageBudget;omega
    · rw [hM,List.reverse_nil,List.nil_append];exact s1_queue D old
  · have hNE:F.Nonempty:=Finset.ne_empty_iff_nonempty.mp hF
    have hMult:2^v≤remaining.card:=class_exponent_le_current E remaining hNE
    have hMultW:2^v≤W:=hMult.trans hrW
    have hf:s1 D old (.classPart .flag)=[true]:=by rw [hflag,decide_eq_true hNE]
    obtain ⟨p,hp,mult,hM,hmLev,hmOut⟩:=mult_stage (s1 D old) D.v W hMultW (s1_mult_ready D old)
    have hshape:∀i,(D.shape i).length≤W:=source_shape_bound D W hradW (fun i=>(hbr i).trans hrW) hrW
    obtain ⟨q,hq,hS,_⟩:=shape_stage (s2 D old mult) D.shape W hshape (s2_shape_ready D old mult hmLev)
    have hResReady:=s3_res_ready D old mult hmLev
    obtain ⟨j,hj,hI⟩:=restricted_stage (s3 D old mult) labelsList inc remaining hResReady
    have hI':Ticks (TM2.step (machine d)) j ⟨some (.restricted (.copy false (.read false))),none,s3 D old mult⟩
        ⟨some (.numeric (.caps (.seed 0))),none,s4 D old mult inc'⟩:=hI
    let U:=GridNumericGuard.scalarU D.r D.A D.v
    obtain ⟨hU,hV,hL⟩:=GridNumericGuard.source_caps_bounds D.r D.A D.v D.b hbr
    obtain ⟨k,hk,nums,hNumRun,hTotal,hQ,hNSrc⟩:=numeric_stage (s4 D old mult inc') D.w D.globalN (D.rad 0) D.r D.A D.v D.b U U m S
      hr hA hb hU hV hL hg0 hm hrm hbr hg hRg hw (s4_num_ready D old mult inc' hmLev hmOut)
    have hk':k≤numP:=hk.trans (hNum hMult)
    have hQ':s5 D old mult inc' nums (.numeric (GridNumericGuard.quota d))=List.replicate D.quota true:=
      s5_quota D old mult inc' nums hQ
    let tot:=n+1+p+q+j+k
    have hPrefix:Ticks (TM2.step (machine d)) tot (input D.src old) ⟨some .quotaGuard,none,s5 D old mult inc' nums⟩:=
      ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hCls' (class_guard_true _ hf)) hM) hS) hI') hNumRun
    have hp':p≤3*W+4+1+W*(W+2)+2+1+W+3:=by
      have hp0:D.v≤W:=hvW
      exact hp.trans (by gcongr)
    have hj':j≤5*W+4*W+12:=by
      change j≤5*(Recount.recountWire (rawRequests rz inc)).length+4*C+12 at hj
      exact hj.trans (by gcongr)
    by_cases hZero:D.quota=0
    · have hGuard:s5 D old mult inc' nums (.numeric (GridNumericGuard.quota d))=[]:=by rw [hQ',hZero];rfl
      have hSkip:=WeightedGroup.skip_group (b:=b) order (fun i x=>List.mem_ofFn.mpr ⟨rz i x,by simp⟩)
        seed E remaining globalN A v hN costMid costLast (Or.inr hZero)
      have hM':masks=[]:=by unfold masks;rw [hSkip];rfl
      refine ⟨tot+1,?_,s5 D old mult inc' nums,ticks_join hPrefix (quota_guard_false _ hGuard),s5_src D old mult inc' nums hmLev hNSrc,?_⟩
      · unfold stageBudget tot;omega
      · rw [hM',List.reverse_nil,List.nil_append];exact s5_queue D old mult inc' nums
    · have hPos:0<D.quota:=Nat.pos_of_ne_zero hZero
      have hguard:=quota_guard_true (s5 D old mult inc' nums) D.quota hPos hQ'
      have hInc:=PivotRestrictRequests.restrict_incidence_correct E inc remaining hinc
      obtain ⟨t,ht,hG⟩:=WeightedGroupProvision.encoded_literal_uniform rz seed E remaining globalN A v hR hN hC hb costMid costLast
        Lims hB hRT hF hPos incR hInc W hRW hNW hCW hQuota
        (fun i=>by rw [GridChosenProvision.size_rad rz];exact hradW i) hbW hWire' hrW acc
      have hWords:=actual_group_words Lims rz E inc remaining globalN A v hinc hrad hB hRT
      change groupWords D inc'=_ at hWords
      rw [←hWords] at hG
      let new:=TrialList.queueWire (masks.reverse++acc)
      have hG':Ticks (TM2.step (WeightedGroupProvision.machine d (a d) (by unfold a GridPrep.sampleA;omega))) t
          (WeightedGroupProvision.input (groupWords D inc') old)
          ⟨none,none,WeightedGroupProvision.owners (groupWords D inc') (WeightedGroupProvision.parked new)⟩:=hG
      have hRun:=group_stage (s5 D old mult inc' nums) (groupWords D inc') old new t
        (s5_group_ready D old mult inc' nums hmLev hNSrc hPos hQ) hG'
      have ht':t≤groupP:=ht.trans hGroup
      refine ⟨tot+1+t,?_,groupState (s5 D old mult inc' nums) (groupWords D inc') new,
        ticks_join (ticks_join hPrefix hguard) hRun,final_src D old mult inc' nums hmLev hNSrc new,final_queue _ _ _⟩
      unfold stageBudget tot;omega
end
end SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
