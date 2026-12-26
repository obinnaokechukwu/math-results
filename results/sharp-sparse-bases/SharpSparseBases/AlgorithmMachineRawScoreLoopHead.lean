module
public import SharpSparseBases.AlgorithmMachineRawScoreLoopRelations

/-! One complete raw source signed contribution with all actual source
preparation, denominator selection, DP and physical retirement. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawScoreLoop
set_option synthInstance.maxSize 1000
open Turing
open StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)

def Job.scoreBound (j : Job) (ds : List ℕ) : ℕ :=
  RawScore.rawScoreBound j.b j.width j.pad j.M j.caps j.factors.length ds.length
def Job.storageBound (j : Job) (ds : List ℕ) : ℕ :=
  RawScore.rawInputBound j.b j.width j.pad j.M j.caps j.factors.length ds.length+4*j.scoreBound ds
def Job.price (j : Job) (ds : List ℕ) : ℕ :=
  2+(FieldPacket.wire j.fields).length+1+1+j.scoreBound ds+
    (10*(j.storageBound ds+1)+2*j.accWidth+3)

theorem encoded_head (j : Job) (v pos neg : ℕ) (ds : List ℕ) (tail : List Bool)
    (hj : j.Valid ds) (hv : j.accWidth=v)
    (hf : j.contribution ds+(if j.sign then pos else neg)<2^v) :
    ∃ n≤j.price ds,Ticks (TM2.step machine) n
      (cfg (some .next) none (bits v pos) (bits v neg) (MultiplierProduct.wire v ds) (j.wire++tail))
      (cfg (some .next) none
        (bits v (if j.sign then j.contribution ds+pos else pos))
        (bits v (if j.sign then neg else j.contribution ds+neg)) (MultiplierProduct.wire v ds) tail) := by
  let a:=if j.sign then pos else neg
  let posWord:=bits v pos
  let negWord:=bits v neg
  let den:=MultiplierProduct.wire v ds
  have hh:=header_step posWord negWord den j tail
  let c₀:=cfg (some (.load j.sign (.marker 0))) (some j.sign) posWord negWord den
    (FieldPacket.wire j.fields++tail)
  have hp:=FieldPacket.read_all j.fields tail (some j.sign)
  have hrel : Related packetLayout (Phase.load j.sign) (fun _=>.reset j.sign)
      (FieldPacket.cfg (some (.marker 0)) (some j.sign) (fun _=>[]) (FieldPacket.wire j.fields++tail)) c₀ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [packet_project]
    cases k with
    | none=>rfl
    | some i=>
      change (if fieldSlot i=denominatorBank then den else [])=[]
      rw [ite_eq_right (field_not_den i)]
  obtain ⟨u,hu,hview,hframe⟩:=halt_to_next packetLayout (Phase.load j.sign) (fun _=>.reset j.sign)
    FieldPacket.machine machine (fun _=>rfl) hp hrel
  have hreset : TM2.step machine ⟨some (.reset j.sign),some false,u⟩=
      some ⟨some (.score j.sign (.prep (.odo (.init .next)))),none,u⟩ := rfl
  have hpacket : ∀ i,u (.inl (fieldSlot i))=j.fields i := by
    intro i
    have h:=congrFun hview (some i)
    rw [packet_project] at h
    exact h
  have htail : u stream=tail := by
    have h:=congrFun hview none
    rw [packet_project] at h
    exact h
  have hacc : ∀ s,u (accBank s)=if s then posWord else negWord := by
    intro s
    rw [hframe _ (by intro k e;cases k <;> cases e)]
    cases s <;> rfl
  have hnotfield : ∀ k,fieldAt k=none→k≠denominatorBank→u (.inl k)=[] := by
    intro k hk hden
    rw [hframe _ (by
      intro b e
      cases b with
      | none=>cases e
      | some i=>
        change Sum.inl k=Sum.inl (fieldSlot i) at e
        have he:=Sum.inl.inj e
        rw [he,fieldAt_slot] at hk
        contradiction)]
    change (if k=denominatorBank then den else [])=[]
    rw [ite_eq_right hden]
  have hden : u (.inl denominatorBank)=den := by
    rw [hframe _ (by
      intro k e
      cases k with
      | none=>cases e
      | some i=>exact field_not_den i (Sum.inl.inj e).symm)]
    rfl
  have htemp : u retireTemp=[] := by
    rw [hframe _ (by intro k e;cases k <;> cases e)]
    rfl
  have hscoreRel:=score_related j v pos neg ds a rfl hv u hpacket hnotfield hden hacc
  obtain ⟨hcap,hmon,hq,hT,hW,hM,hnum,hds,hindex,hmag⟩:=hj
  obtain ⟨pre,post,target,hSplit,hidx⟩:=split_index ds j.index hindex
  have hmag' : j.magnitude ds=j.numerator*(pre++post).prod := by
    unfold Job.magnitude
    rw [hSplit,←hidx,otherDen_split]
  have hden' : ∀ y∈pre++post,0<y ∧ y<2^j.accWidth := by
    intro y hy
    apply hds
    rw [hSplit]
    rcases List.mem_append.mp hy with hy|hy <;> simp [hy]
  have hnum':j.numerator<2^j.accWidth:=hnum
  have hmagfit:j.numerator*(pre++post).prod<2^j.accWidth:=hmag' ▸ hmag
  have hcfit : j.numerator*(pre++post).prod*lookup (coefficientDP j.caps j.factors) j.query+a<2^j.accWidth := by
    rw [←hmag',hv]
    exact hf
  obtain ⟨i,hi,n,hn,r,ht⟩:=RawScore.encoded j.b j.T j.W j.M j.caps j.factors j.query hcap hmon hq hT hW hM
    j.pad a j.numerator pre post target hnum' hden' hmagfit hcfit
  have hn' : n≤j.scoreBound ds := by
    have h:=RawScore.price_bound j.b j.width j.pad j.M j.caps j.query j.factors pre post target i
      hcap hmon hM hq hi
    unfold Job.scoreBound
    rw [hSplit]
    exact hn.trans h
  have hrawStart : RawScore.input j.b j.width j.pad a j.numerator pre.length j.caps j.query j.factors
      (pre++target::post)=RawScore.input j.b j.width j.pad a j.numerator j.index j.caps j.query j.factors ds := by
    rw [hidx,←hSplit]
  have hrawOut : RawScore.owners
      (ScoreTerm.owners
        (CountCoefficient.output j.width (encodeRow j.width (coefficientDP j.caps j.factors)) []).stk
        (MulAdd.afterAdd j.accWidth (j.numerator*(pre++post).prod) j.value a) [] [])
      (RawCompactPrep.output j.b j.width j.caps j.factors j.query).stk
      (SelectedMultiplier.output j.accWidth (j.numerator*(pre++post).prod) (pre++target::post)).stk =
      j.spentStacks a ds := by
    rw [←hSplit,←hmag']
    rfl
  change Ticks (TM2.step RawScore.machine) n
      (RawScore.input j.b j.width j.pad a j.numerator pre.length j.caps j.query j.factors (pre++target::post))
      ⟨none,r,RawScore.owners
        (ScoreTerm.owners
          (CountCoefficient.output j.width (encodeRow j.width (coefficientDP j.caps j.factors)) []).stk
          (MulAdd.afterAdd j.accWidth (j.numerator*(pre++post).prod) j.value a) [] [])
        (RawCompactPrep.output j.b j.width j.caps j.factors j.query).stk
        (SelectedMultiplier.output j.accWidth (j.numerator*(pre++post).prod) (pre++target::post)).stk⟩ at ht
  rw [hrawStart,hrawOut] at ht
  obtain ⟨z,hz,hzView,hzFrame⟩:=halt_to_next (scoreLayout j.sign) (Phase.score j.sign)
    (fun _=>.retire j.sign (.clear 0)) RawScore.machine machine (fun _=>rfl) ht hscoreRel
  have hscore : ∀ k,z (scoreSlot j.sign k)=j.spentStacks a ds k := by
    intro k
    have h:=congrFun hzView k
    rw [score_project] at h
    exact h
  have hscoreFrame : ∀ k,(∀ b,k≠scoreSlot j.sign b)→z k=u k := hzFrame
  have hztemp : z retireTemp=[]:=by rw [hscoreFrame _ (score_temp_frame j.sign)];exact htemp
  have hretire:=retire_related j a ds r z hscore hztemp
  have hBound := RawScore.input_bound j.b j.width j.pad a j.numerator j.index j.caps j.query j.factors ds
  have hOutBound:=run_bound RawScore.machine ht _ 4 hBound RawScore.stack_calls
  have hInputLe:RawScore.inputLength j.b j.width j.pad j.index j.caps j.query j.factors ds≤
      RawScore.rawInputBound j.b j.width j.pad j.M j.caps j.factors.length ds.length := by
    rw [hSplit,←hidx]
    exact RawScore.inputLength_bound j.b j.width j.pad j.M j.caps j.query j.factors pre post target
      hcap hmon hM hq
  have hStorage : Bounded (j.spentStacks a ds) (j.storageBound ds) :=
    bound_mono hOutBound (by unfold Job.storageBound;omega)
  have hFields (k : Fin 10) : (j.retired k).length≤j.storageBound ds := by
    have he:=hStorage (retireField k)
    rw [Job.spentStacks_eq,ite_eq_right (retire_not_result k),ite_eq_right (retire_not_den k),retireAt_slot] at he
    exact he
  obtain ⟨m,hm,hrt⟩:=RawRetire.encoded j.retired (bits j.accWidth (j.contribution ds+a)) r (j.storageBound ds) hFields
  obtain ⟨t,ht',htView,htFrame⟩:=halt_to_next (retireLayout j.sign) (Phase.retire j.sign)
    (fun _=>.next) RawRetire.machine machine (fun _=>rfl) hrt hretire
  have hret : ∀ k,t (retireSlot j.sign k)=
      RawRetire.owners (fun _=>[]) [] (bits j.accWidth (j.contribution ds+a)) [] k := by
    intro k
    have h:=congrFun htView k
    rw [retire_project] at h
    exact h
  have hretFrame : ∀ k,(∀ j',k≠retireSlot j.sign j')→t k=z k := htFrame
  have he:=final_owners j v pos neg ds tail hv u z t a rfl hnotfield htail hacc hscore hscoreFrame hret hretFrame
  rw [he] at ht'
  refine ⟨2+((FieldPacket.wire j.fields).length+1)+1+n+m,?_,
    ticks_join (ticks_join (ticks_join (ticks_join hh hu) (ticks_one hreset)) hz) ht'⟩
  rw [bits_length] at hm
  unfold Job.price
  omega

end SharpSparseBases.Algorithm.Binary.RawScoreLoop
