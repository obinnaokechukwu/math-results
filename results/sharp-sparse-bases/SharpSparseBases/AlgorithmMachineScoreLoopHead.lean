module
public import SharpSparseBases.AlgorithmMachineScoreLoopOwners

/-! # Actual one signed score packet, including cleanup
The finite header chooses the positive or negative accumulator.
A paid parser loads the actual nine physical fields. The address
and coefficient program updates the selected accumulator, and all
four occupied retired source banks are physically drained before
moving the result back. The other accumulator and suffix are framed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ScoreLoop
set_option synthInstance.maxSize 1000
open Turing
open StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)

theorem packet_project (s : ∀ b,List (Alphabet b)) (k : ScorePacket.Bank) :
    project packetLayout s k=s (packetSlot k) := by
  change (s (packetSlot k)).map id=_
  simp
theorem score_project (v : Bool) (s : ∀ b,List (Alphabet b)) (k : AddressScore.Bank) :
    project (scoreLayout v) s k=s (scoreSlot v k) := by
  change (s (scoreSlot v k)).map id=_
  simp
theorem retire_project (v : Bool) (s : ∀ b,List (Alphabet b)) (k : ScoreRetire.Bank) :
    project (retireLayout v) s k=s (retireSlot v k) := by
  change (s (retireSlot v k)).map id=_
  simp

set_option linter.unusedSimpArgs false in
private theorem header_step (pos neg : List Bool) (j : Job) (tail : List Bool) :
    Ticks (TM2.step machine) 2
      (cfg (some .next) none pos neg (j.wire++tail))
      (cfg (some (.load j.sign (.marker 0))) (some j.sign) pos neg (ScorePacket.wire j.fields++tail)) := by
  have h₁ : TM2.step machine (cfg (some .next) none pos neg (j.wire++tail))=
      some (cfg (some .sign) (some true) pos neg (j.sign::(ScorePacket.wire j.fields++tail))) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,Job.wire,stream,Function.update]
    funext k
    cases k with
    | inl k=>rfl
    | inr k=>cases k <;> rename_i j <;> cases j <;> rfl
  have h₂ : TM2.step machine (cfg (some .sign) (some true) pos neg (j.sign::(ScorePacket.wire j.fields++tail)))=
      some (cfg (some (.load j.sign (.marker 0))) (some j.sign) pos neg (ScorePacket.wire j.fields++tail)) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,stream,Function.update]
    funext k
    cases k with
    | inl k=>rfl
    | inr k=>cases k <;> rename_i j <;> cases j <;> rfl
  exact Ticks.cons h₁ (ticks_one h₂)

def Job.addressPrice (j : Job) : ℕ :=
  AddressAction.price j.b j.width (baseTable j.caps) (AddressAction.factorActions j.caps j.factors) [false]
def Job.scorePrice (j : Job) : ℕ :=
  j.addressPrice+
  (j.D*(2*j.width+3)+FactorLoop.factorMajorant j.width j.D j.M j.factors.length+
    2*j.offset+3*j.width+12+(2*j.width+j.pad+4)+(20*j.accWidth^2+26*j.accWidth+11)+1)+2
def Job.retirePrice (j : Job) : ℕ :=
  j.D*j.width+j.width+j.accWidth+j.table.length+2*j.accWidth+7
def Job.price (j : Job) : ℕ :=
  2+(ScorePacket.wire j.fields).length+1+1+j.scorePrice+j.retirePrice

theorem retire_related (j : Job) (a : ℕ) (r : Register)
    (z : ∀ b,List (Alphabet b))
    (hscoreView : ∀ k,z (scoreSlot j.sign k)=j.spentStacks a k)
    (htemp : z retireTemp=[]) :
    Related (retireLayout j.sign) (Phase.retire j.sign) (fun _=>.next)
      (ScoreRetire.active (.clear 0) r (ScoreRetire.owners
        (encodeRow j.width (coefficientDP j.caps j.factors)) (RowLoop.zeroWord j.width)
        (bits j.accWidth j.value) j.table (bits j.accWidth (j.contribution+a)) [] []))
      ⟨some (.retire j.sign (.clear 0)),r,z⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [retire_project]
    cases k with
    | row=>change z (scoreSlot j.sign row)=_;rw [hscoreView,Job.spentStacks_eq];rfl
    | zero=>change z (scoreSlot j.sign zero)=_;rw [hscoreView,Job.spentStacks_eq];rfl
    | factor=>change z (scoreSlot j.sign factor)=_;rw [hscoreView,Job.spentStacks_eq];rfl
    | table=>change z (scoreSlot j.sign table)=_;rw [hscoreView,Job.spentStacks_eq];rfl
    | result=>change z (scoreSlot j.sign result)=_;rw [hscoreView,Job.spentStacks_eq];rfl
    | running=>change z (scoreSlot j.sign running)=_;rw [hscoreView,Job.spentStacks_eq];rfl
    | temp=>
      change z retireTemp=[]
      exact htemp

theorem score_shadow_running (s : Bool) (b : AddressScore.Bank) :
    (Sum.inl running : Bank) ≠ scoreSlot s b := by
  unfold scoreSlot
  split
  · intro e;cases e
  · rename_i h
    intro e
    exact h (Sum.inl.inj e).symm

theorem score_stream_frame (s : Bool) (b : AddressScore.Bank) : stream≠scoreSlot s b := by
  unfold scoreSlot
  split <;> intro e <;> cases e

theorem score_other_acc (s k : Bool) (hk : k≠s) (b : AddressScore.Bank) :
    accBank k≠scoreSlot s b := by
  unfold scoreSlot
  split
  · intro e
    exact hk (Sum.inl.inj (Sum.inr.inj e))
  · intro e;cases e

theorem score_temp_frame (s : Bool) (b : AddressScore.Bank) : retireTemp≠scoreSlot s b := by
  unfold scoreSlot
  split <;> intro e <;> cases e

theorem retire_outside (s : Bool) (k : AddressScore.Bank)
    (hr : k≠row) (hz : k≠zero) (hf : k≠factor) (ht : k≠table) (ho : k≠result)
    (b : ScoreRetire.Bank) : (Sum.inl k : Bank)≠retireSlot s b := by
  intro e
  cases b with
  | row=>exact hr (Sum.inl.inj e)
  | zero=>exact hz (Sum.inl.inj e)
  | factor=>exact hf (Sum.inl.inj e)
  | table=>exact ht (Sum.inl.inj e)
  | result=>exact ho (Sum.inl.inj e)
  | _=>cases e

theorem retire_stream_frame (s : Bool) (b : ScoreRetire.Bank) : stream≠retireSlot s b := by
  intro e;cases b <;> cases e

theorem retire_other_acc (s k : Bool) (hk : k≠s) (b : ScoreRetire.Bank) :
    accBank k≠retireSlot s b := by
  intro e
  cases b with
  | running=>exact hk (Sum.inl.inj (Sum.inr.inj e))
  | _=>cases e

theorem final_owners (j : Job) (v pos neg : ℕ) (tail : List Bool)
    (hv : j.accWidth=v) (u z t : ∀ b,List (Alphabet b))
    (a : ℕ) (ha : a=if j.sign then pos else neg)
    (hnotfield : ∀ k,fieldAt k=none→u (.inl k)=[])
    (htail : u stream=tail)
    (hacc : ∀ s,u (accBank s)=if s then bits v pos else bits v neg)
    (hscoreView : ∀ k,z (scoreSlot j.sign k)=j.spentStacks a k)
    (hscoreFrame : ∀ k,(∀ b,k≠scoreSlot j.sign b)→z k=u k)
    (hret : ∀ k,t (retireSlot j.sign k)=
      ScoreRetire.owners [] [] [] [] [] (bits j.accWidth (j.contribution+a)) [] k)
    (hretFrame' : ∀ k,(∀ b,k≠retireSlot j.sign b)→t k=z k) :
    t=owners (bits v (if j.sign then j.contribution+pos else pos))
        (bits v (if j.sign then neg else j.contribution+neg)) tail := by
    funext k
    cases k with
    | inl k=>
      change t (.inl k)=[]
      by_cases hrow:k=row
      · subst k;exact hret .row
      by_cases hzero:k=zero
      · subst k;exact hret .zero
      by_cases hfactor:k=factor
      · subst k;exact hret .factor
      by_cases htable:k=table
      · subst k;exact hret .table
      by_cases hresult:k=result
      · subst k;exact hret .result
      rw [hretFrame' _ (retire_outside j.sign k hrow hzero hfactor htable hresult)]
      by_cases hk:k=running
      · subst k
        rw [hscoreFrame _ (score_shadow_running j.sign),hnotfield _ (by decide)]
      · have heq:scoreSlot j.sign k=.inl k := by unfold scoreSlot;rw [ite_eq_right hk]
        rw [←heq,hscoreView,Job.spentStacks_eq]
        simp [hrow,hzero,hfactor,htable,hresult]
    | inr k=>
      cases k with
      | inr k=>
        cases k
        · change t stream=tail
          rw [hretFrame' _ (retire_stream_frame j.sign),hscoreFrame _ (score_stream_frame j.sign)]
          exact htail
        · exact hret .temp
      | inl k=>
        by_cases hk:k=j.sign
        · subst k
          have h:=hret ScoreRetire.Bank.running
          change t (accBank j.sign)=bits j.accWidth (j.contribution+a) at h
          rw [hv] at h
          cases hs:j.sign
          · rw [hs] at h
            simpa only [ha,hs,Bool.false_eq_true,ite_false,owners,accBank] using h
          · rw [hs] at h
            simpa only [ha,hs,ite_true,owners,accBank] using h
        · change t (accBank k)=_
          rw [hretFrame' _ (retire_other_acc j.sign k hk),
            hscoreFrame _ (score_other_acc j.sign k hk),hacc]
          cases k
          · cases hs:j.sign
            · exact False.elim (hk hs.symm)
            · rfl
          · cases hs:j.sign
            · rfl
            · exact False.elim (hk hs.symm)

theorem encoded_head (j : Job) (v pos neg : ℕ) (tail : List Bool)
    (hj : j.Valid) (hv : j.accWidth=v)
    (hf : j.contribution+(if j.sign then pos else neg)<2^v) :
    ∃ n≤j.price,Ticks (TM2.step machine) n (cfg (some .next) none (bits v pos) (bits v neg) (j.wire++tail))
      (cfg (some .next) none
        (bits v (if j.sign then j.contribution+pos else pos))
        (bits v (if j.sign then neg else j.contribution+neg)) tail) := by
  let a:=if j.sign then pos else neg
  let posWord:=bits v pos
  let negWord:=bits v neg
  have hh:=header_step posWord negWord j tail
  let c₀:=cfg (some (.load j.sign (.marker 0))) (some j.sign) posWord negWord (ScorePacket.wire j.fields++tail)
  have hp:=ScorePacket.read_all j.fields tail (some j.sign)
  have hrel : Related packetLayout (Phase.load j.sign) (fun _=>.reset j.sign)
      (ScorePacket.cfg (some (.marker 0)) (some j.sign) (fun _=>[]) (ScorePacket.wire j.fields++tail)) c₀ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [packet_project]
    cases k <;> rfl
  obtain ⟨u,hu,hview,hframe⟩:=halt_to_next packetLayout (Phase.load j.sign) (fun _=>.reset j.sign)
    ScorePacket.machine machine (fun _=>rfl) hp hrel
  have hreset : TM2.step machine ⟨some (.reset j.sign),some false,u⟩=
      some ⟨some (.score j.sign (.address .next)),none,u⟩ := rfl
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
  have hnotfield : ∀ k,fieldAt k=none→u (.inl k)=[] := by
    intro k hk
    rw [hframe _ (by
      intro b e
      cases b with
      | none=>cases e
      | some i=>
        change Sum.inl k=Sum.inl (fieldSlot i) at e
        have he:=Sum.inl.inj e
        rw [he,fieldAt_slot] at hk
        contradiction)]
    rfl
  have htemp : u retireTemp=[] := by
    rw [hframe _ (by intro k e;cases k <;> cases e)]
    rfl
  have hscoreRel : Related (scoreLayout j.sign) (Phase.score j.sign)
      (fun _=>.retire j.sign (.clear 0))
      (AddressScore.input j.D j.width j.offset j.pad j.magnitude a j.queue j.table)
      ⟨some (.score j.sign (.address .next)),none,u⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [score_project]
    change u (scoreSlot j.sign k)=j.startStacks a k
    rw [Job.startStacks_eq]
    by_cases hk:k=running
    · subst k
      change u (accBank j.sign)=bits j.accWidth a
      rw [hacc,hv]
      cases h:j.sign <;> simp only [Bool.false_eq_true,ite_false,ite_true,h,a,posWord,negWord]
    · have hs : scoreSlot j.sign k=.inl k := by unfold scoreSlot;rw [ite_eq_right hk]
      rw [hs,ite_eq_right hk]
      cases h:fieldAt k with
      | none=>exact hnotfield k h
      | some i=>rw [←fieldAt_some k i h];exact hpacket i
  obtain ⟨hcap,hmon,hT,hW,hM,hindex,hmag⟩:=hj
  obtain ⟨s,hs,hsLen⟩:=CountCoefficient.source_split j.caps j.factors j.query j.index hindex
  have hfit : j.magnitude*lookup (coefficientDP j.caps j.factors) j.query+a<2^j.accWidth := by
    rw [hv]
    exact hf
  obtain ⟨n,hn,r,ht⟩:=AddressScore.encoded j.caps j.factors j.b j.T j.W j.M hcap hmon hT hW hM
    j.query s hs j.pad j.magnitude a hmag hfit
  rw [hsLen] at ht hn
  obtain ⟨z,hz,hzView,hzFrame⟩:=halt_to_next (scoreLayout j.sign) (Phase.score j.sign)
    (fun _=>.retire j.sign (.clear 0)) AddressScore.machine machine (fun _=>rfl) ht hscoreRel
  have hscoreView : ∀ k,z (scoreSlot j.sign k)=j.spentStacks a k := by
    intro k
    have h:=congrFun hzView k
    rw [score_project] at h
    exact h
  have hscoreFrame : ∀ k,(∀ b,k≠scoreSlot j.sign b)→z k=u k := by
    intro k h
    exact hzFrame k h
  have hztemp : z retireTemp=[] := by
    rw [hscoreFrame _ (score_temp_frame j.sign)]
    exact htemp
  have hretireRel:=retire_related j a r z hscoreView hztemp
  have hretire:=ScoreRetire.encoded (encodeRow j.width (coefficientDP j.caps j.factors))
    (RowLoop.zeroWord j.width) (bits j.accWidth j.value) j.table
    (bits j.accWidth (j.contribution+a)) r
  obtain ⟨t,ht',hretView,hretFrame⟩:=halt_to_next (retireLayout j.sign) (Phase.retire j.sign)
    (fun _=>.next) ScoreRetire.machine machine (fun _=>rfl) hretire hretireRel
  have hret : ∀ k,t (retireSlot j.sign k)=
      ScoreRetire.owners [] [] [] [] [] (bits j.accWidth (j.contribution+a)) [] k := by
    intro k
    have h:=congrFun hretView k
    rw [retire_project] at h
    exact h
  have hretFrame' : ∀ k,(∀ b,k≠retireSlot j.sign b)→t k=z k := by
    intro k h
    exact hretFrame k h
  have he:=final_owners j v pos neg tail hv u z t a rfl hnotfield htail hacc hscoreView hscoreFrame hret hretFrame'
  rw [he] at ht'
  refine ⟨2+((ScorePacket.wire j.fields).length+1)+1+n+
      ((encodeRow j.width (coefficientDP j.caps j.factors)).length+
      (RowLoop.zeroWord j.width).length+(bits j.accWidth j.value).length+j.table.length+
      2*(bits j.accWidth (j.contribution+a)).length+7),?_,
    ticks_join (ticks_join (ticks_join (ticks_join hh hu) (ticks_one hreset)) hz) ht'⟩
  have hrows : (encodeRow j.width (coefficientDP j.caps j.factors)).length=j.D*j.width := by
    rw [encodeRow_length,coefficientDP_length]
    rfl
  rw [hrows]
  simp only [RowLoop.zeroWord,List.length_replicate,bits_length,Job.price,Job.retirePrice]
  change n≤j.scorePrice at hn
  omega

end SharpSparseBases.Algorithm.Binary.ScoreLoop
