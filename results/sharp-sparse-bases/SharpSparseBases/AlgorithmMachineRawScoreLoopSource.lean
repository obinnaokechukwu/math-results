module
public import SharpSparseBases.AlgorithmMachineRawScoreLoopTape
public import SharpSparseBases.AlgorithmMachineSignedScoreSource

/-! Actual literal source terms map to raw compact jobs in original
order, with each normalized numerator and one shared denominator
table. The machine computes cleared magnitudes physically, while the
source bridge proves exact positive/negative score semantics. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawScoreLoop
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
set_option synthInstance.maxSize 1000

def sourceJob {α : Type} (b T W M V : ℕ) (pre : List α) (ss : List (List α))
    (t : CoefficientTerm α) (i : ℕ) : Job :=
  let fs:=aggregate (sampleOf t.factors pre ss)
  let w:=FactorLoop.commonWidth fs T W
  ⟨t.caps,fs,b,T,W,M,t.query,V-w,t.multiplier.num.natAbs,i,decide (0≤t.multiplier.num)⟩

def sourceJobs {α : Type} (b T W M V : ℕ) (pre : List α) (ss : List (List α))
    (ts : List (CoefficientTerm α)) : List Job :=
  List.ofFn fun i : Fin ts.length=>sourceJob b T W M V pre ss ts[i] i.val

private theorem split_get {α : Type} (ts : List α) (i : Fin ts.length) :
    ts=ts.take i.val++ts[i]::ts.drop (i.val+1) := by
  have hdrop:=List.drop_eq_getElem_cons i.isLt
  calc
    ts=(ts.take i.val)++ts.drop i.val:=(List.take_append_drop i.val ts).symm
    _=_:=by rw [hdrop];rfl

theorem cleared_at_index {α : Type} (ts : List (CoefficientTerm α)) (i : Fin ts.length) :
    let ds:=SelectedMultiplier.denominators ts
    let t:=ts[i]
    (clearedTerms ts)[i.val]?=
      some (t.multiplier.num*(((otherDen ds i.val).prod):ℤ),t) := by
  intro ds t
  let pre:=ts.take i.val
  let post:=ts.drop (i.val+1)
  have hs:ts=pre++t::post:=split_get ts i
  have hp:pre.length=i.val:=by simp [pre]
  have hd : ds=SelectedMultiplier.denominators pre++t.multiplier.den::SelectedMultiplier.denominators post := by
    unfold ds
    conv_lhs=>rw [hs]
    simp [SelectedMultiplier.denominators]
  have ho:otherDen ds i.val=SelectedMultiplier.denominators pre++SelectedMultiplier.denominators post := by
    rw [hd,←hp]
    have he : (SelectedMultiplier.denominators pre).length=pre.length:=by simp [SelectedMultiplier.denominators]
    rw [←he,otherDen_split]
  have h:=SelectedMultiplier.cleared_at pre post t
  rw [←hs,hp] at h
  rw [ho]
  simpa [SelectedMultiplier.denominators] using h

private theorem den_prod_pos (ds : List ℕ) (h : ∀ d∈ds,0<d) : 0<ds.prod := by
  induction ds with
  | nil=>decide
  | cons d ds ih=>exact Nat.mul_pos (h d (by simp)) (ih (fun d hd=>h d (by simp [hd])))

private theorem otherDen_pos {α : Type} (ts : List (CoefficientTerm α)) (i : Fin ts.length) :
    0<(otherDen (SelectedMultiplier.denominators ts) i.val).prod := by
  let pre:=ts.take i.val
  let post:=ts.drop (i.val+1)
  let t:=ts[i]
  have hs:ts=pre++t::post:=split_get ts i
  have hp:pre.length=i.val:=by simp [pre]
  have hd : SelectedMultiplier.denominators ts=
      SelectedMultiplier.denominators pre++t.multiplier.den::SelectedMultiplier.denominators post := by
    conv_lhs=>rw [hs]
    simp [SelectedMultiplier.denominators]
  rw [hd,←hp]
  have he:(SelectedMultiplier.denominators pre).length=pre.length:=by simp [SelectedMultiplier.denominators]
  rw [←he,otherDen_split]
  apply den_prod_pos
  intro y hy
  rcases List.mem_append.mp hy with hy|hy <;>
    obtain ⟨u,_,rfl⟩:=List.mem_map.mp hy <;> exact u.multiplier.den_pos

theorem sourceJobs_components {α : Type} (b T W M V : ℕ) (pre : List α) (ss : List (List α))
    (ts : List (CoefficientTerm α)) (sgn : Bool) :
    ((sourceJobs b T W M V pre ss ts).map fun j=>
        if j.sign=sgn then j.contribution (SelectedMultiplier.denominators ts) else 0)=
      ((clearedTerms ts).map fun p=>if decide (0≤p.1)=sgn then p.1.natAbs*coefficientCount p.2 pre ss else 0) := by
  apply List.ext_getElem
  · simp [sourceJobs,clearedTerms_length]
  · intro n hn hm
    have hi:n<ts.length:=by simpa [sourceJobs] using hn
    let i:Fin ts.length:=⟨n,hi⟩
    have hc:=cleared_at_index ts i
    have he:n<(clearedTerms ts).length:=by simpa [clearedTerms_length] using hi
    change (clearedTerms ts)[n]?=some _ at hc
    rw [List.getElem?_eq_getElem he,Option.some.injEq] at hc
    simp only [List.getElem_map,sourceJobs,List.getElem_ofFn]
    rw [hc]
    let d:=(otherDen (SelectedMultiplier.denominators ts) i.val).prod
    have hd:0<(d:ℤ):=by exact_mod_cast otherDen_pos ts i
    have hs : (0≤ts[i].multiplier.num*d)↔0≤ts[i].multiplier.num := by
      exact mul_nonneg_iff_of_pos_right hd
    change (if decide (0≤ts[i].multiplier.num)=sgn then
      ts[i].multiplier.num.natAbs*d*coefficientCount ts[i] pre ss else 0)=
      (if decide (0≤ts[i].multiplier.num*(d:ℤ))=sgn then
        (ts[i].multiplier.num*(d:ℤ)).natAbs*coefficientCount ts[i] pre ss else 0)
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    by_cases h : 0≤ts[i].multiplier.num
    · have hh:=hs.mpr h
      simp only [h,hh,decide_true]
    · have hh:¬0≤ts[i].multiplier.num*(d:ℤ):=fun hp=>h (hs.mp hp)
      simp only [h,hh,decide_false]

theorem sourceJobs_pos {α : Type} (b T W M V : ℕ) (pre : List α) (ss : List (List α))
    (ts : List (CoefficientTerm α)) :
    sumPos (SelectedMultiplier.denominators ts) (sourceJobs b T W M V pre ss ts)=
      (scoreParts (clearedTerms ts) pre ss).1 := by
  have h:=congrArg List.sum (sourceJobs_components b T W M V pre ss ts true)
  simpa [sumPos,scoreParts] using h

theorem sourceJobs_neg {α : Type} (b T W M V : ℕ) (pre : List α) (ss : List (List α))
    (ts : List (CoefficientTerm α)) :
    sumNeg (SelectedMultiplier.denominators ts) (sourceJobs b T W M V pre ss ts)=
      (scoreParts (clearedTerms ts) pre ss).2 := by
  have h:=congrArg List.sum (sourceJobs_components b T W M V pre ss ts false)
  rw [sumNeg,scoreParts]
  convert h using 2 <;> apply List.map_congr_left <;> intro a ha
  · cases a.sign <;> rfl
  · by_cases h : 0≤a.1 <;> simp [h]

theorem weighted_raw_jobs_valid {b N C R : ℕ} (hN : 0<N) (g k : ℕ)
    (I : Fin R→Finset (Fin N)) (marks : Fin R→Fin N→Finset (Fin C))
    (pre : List (ColumnToken b N)) (supports : List (List (ColumnToken b N)))
    (hsupport : ∀ s∈supports,s.length≤N) (hnum : pre.length+supports.length≤b) :
    let ts:=signedTerms b g k I marks
    let A:=signedTermWidth R C N b g k
    let U:=b*(N+4)+1
    let V:=clearedWidth ts.length A U+1
    let jobs:=sourceJobs (k+2) (N+4) 0 (9*(N+1)) V pre supports ts
    (∀ j∈jobs,j.Valid (SelectedMultiplier.denominators ts) ∧ j.accWidth=V) ∧
      (scoreParts (clearedTerms ts) pre supports).1<2^V ∧
      (scoreParts (clearedTerms ts) pre supports).2<2^V := by
  intro ts A U V jobs
  have hn : ∀ t∈ts,t.multiplier.num.natAbs≤2^A :=
    fun t ht=>(signedTerm_normalized_bounds hN g k I marks t ht).1
  have hd : ∀ t∈ts,t.multiplier.den≤2^A :=
    fun t ht=>(signedTerm_normalized_bounds hN g k I marks t ht).2
  have hc : ∀ t∈ts,coefficientCount t pre supports≤2^U := by
    intro t ht
    exact (sampled_coefficient_word t k b N (signedTerms_small g k I marks t ht) pre supports hsupport hnum).1.le
  have hparts:=scoreParts_fits ts pre supports A U hn hd hc
  have hB : 2^(clearedWidth ts.length A U)<2^V := Nat.pow_lt_pow_right (by decide) (by unfold V;omega)
  refine ⟨?_,hparts.1.trans hB,hparts.2.trans hB⟩
  intro j hj
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp hj
  subst j
  let t:=ts[i]
  have ht' : t∈ts:=List.getElem_mem _
  have hshape:=signedTerms_small g k I marks t ht'
  have hk:k<2^(k+2) := by
    have h:=pow_two_ge_succ (k+2);omega
  have h1:1<2^(k+2) := by
    have h:=pow_two_ge_succ (k+2);omega
  obtain ⟨hcap,hquery,hmon⟩:=signedScoreJob_exponent_fits g k (k+2) I marks hk h1 t ht' pre supports
  have hM : ∀ f∈aggregate (sampleOf t.factors pre supports),f.length≤9*(N+1) :=
    fun f hf=>sampled_factor_size _ _ _ N (fun a=>(hshape.2.2 a).1) hsupport f hf
  have hT : ∀ f∈aggregate (sampleOf t.factors pre supports),f.length≤2^(N+4) := by
    intro f hf
    refine (hM f hf).trans ?_
    rw [pow_add]
    have h:=pow_two_ge_succ N
    norm_num
    omega
  have hW : ∀ f∈aggregate (sampleOf t.factors pre supports),∀ m∈f,m.2≤2^0 :=
    fun f hf=>sampled_factor_weights _ _ _ (fun a=>(hshape.2.2 a).2) f hf
  have hv : U≤V:=by unfold V clearedWidth;omega
  have hw : FactorLoop.commonWidth (aggregate (sampleOf t.factors pre supports)) (N+4) 0≤V := by
    unfold FactorLoop.commonWidth
    rw [sampled_aggregate_length,Nat.add_zero]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hnum) 1).trans hv
  let ds:=SelectedMultiplier.denominators ts
  have hidx:=cleared_at_index ts i
  have hmem : (t.multiplier.num*((otherDen ds i.val).prod:ℤ),t)∈clearedTerms ts :=
    List.mem_iff_getElem?.mpr ⟨i.val,hidx⟩
  have hAV:ts.length*A<V:=by unfold V clearedWidth;omega
  have hm : t.multiplier.num.natAbs*(otherDen ds i.val).prod<2^V := by
    have h:=(clearedTerms_weight ts A hn hd _ hmem).trans_lt
      (Nat.pow_lt_pow_right (by decide) hAV)
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using h
  have hlen:1≤ts.length:=by have h:=i.isLt;omega
  have hA:A<V:=by
    have h:=Nat.mul_le_mul_right A hlen
    unfold V clearedWidth
    omega
  have hn':t.multiplier.num.natAbs<2^V:=(hn t ht').trans_lt (Nat.pow_lt_pow_right (by decide) hA)
  have hd':∀ d∈ds,0<d ∧ d<2^V:=by
    intro d hd0
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hd0
    exact ⟨u.multiplier.den_pos,(hd u hu).trans_lt (Nat.pow_lt_pow_right (by decide) hA)⟩
  have hv':(sourceJob (k+2) (N+4) 0 (9*(N+1)) V pre supports t i.val).accWidth=V := by
    unfold sourceJob Job.accWidth Job.width
    exact Nat.add_sub_of_le hw
  refine ⟨?_,hv'⟩
  unfold Job.Valid
  rw [hv']
  exact ⟨hcap,hmon,hquery,hT,hW,hM,hn',hd',by simp [sourceJob,SelectedMultiplier.denominators],hm⟩

theorem weighted_raw_score_one_tape {b N C R : ℕ} (hN : 0<N) (g k : ℕ)
    (I : Fin R→Finset (Fin N)) (marks : Fin R→Fin N→Finset (Fin C))
    (pre : List (ColumnToken b N)) (supports : List (List (ColumnToken b N)))
    (hsupport : ∀ s∈supports,s.length≤N) (hnum : pre.length+supports.length≤b) :
    let ts:=signedTerms b g k I marks
    let A:=signedTermWidth R C N b g k
    let U:=b*(N+4)+1
    let V:=clearedWidth ts.length A U+1
    let js:=sourceJobs (k+2) (N+4) 0 (9*(N+1)) V pre supports ts
    let ds:=SelectedMultiplier.denominators ts
    let parts:=scoreParts (clearedTerms ts) pre supports
    ∃ z : TapeCfg Alphabet Phase Register,∃ t≤clock V ds js,
      TrCfg (output V parts.1 parts.2 ds) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLength V ds js) (input V 0 0 ds js)) z := by
  intro ts A U V js ds parts
  obtain ⟨hj,hp,hn⟩:=weighted_raw_jobs_valid hN g k I marks pre supports hsupport hnum
  have hP : sumPos ds js=parts.1:=sourceJobs_pos _ _ _ _ _ _ _ _
  have hN' : sumNeg ds js=parts.2:=sourceJobs_neg _ _ _ _ _ _ _ _
  obtain ⟨z,t,ht,hr,hs⟩:=encoded_one_tape V 0 0 ds js hj (by rw [Nat.zero_add,hP];exact hp)
    (by rw [Nat.zero_add,hN'];exact hn)
  refine ⟨z,t,ht,?_,hs⟩
  simpa only [Nat.zero_add,hP,hN'] using hr

end SharpSparseBases.Algorithm.Binary.RawScoreLoop
