module
public import SharpSparseBases.AlgorithmMachineSampleGroupAttemptViews
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
open Turing StackLinker CountedStackCompiler
noncomputable section
variable {d:ℕ}
theorem s5_shape_at (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool)
    (z:SampleT0Caps.Bank d→List Bool) (j:SampleShapeWords.Field d):
    s5 D out m inc' z (.shape (.out j))=List.replicate (D.shape j).length (SampleShapeWords.bit j):=by
  cases j with
  | axis i=>by_cases hi:i=0
            · subst i
              have h:=patch_at numSlot numBack num_left (s4 D out m inc') (GridNumericGuard.output z D.w D.globalN (D.rad 0) D.total D.quota).stk .R
              change s5 D out m inc' z (.shape (.out (.axis 0)))=List.replicate (D.rad 0) false at h
              simpa [Data.shape,Data.src,rawWords,SampleShapeWords.bit] using h
            · unfold s5 numState patch
              change (if .shape (.out (.axis 0))=Bank.shape (.out (.axis i)) then _ else _)=_
              rw [ite_eq_right (by intro h;exact hi (by simpa using h.symm))]
              exact s4_shape_at D out m inc' (.axis i)
  | count i=>change s4 D out m inc' (.shape (.out (.count i)))=_;exact s4_shape_at D out m inc' _
  | residual=>change s4 D out m inc' (.shape (.out .residual))=_;exact s4_shape_at D out m inc' _

theorem s5_mult (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool)
    (z:SampleT0Caps.Bank d→List Bool)
    (hz:∀j,z (.src j)=SampleT0Caps.seeded (SampleT0Caps.sourceWords D.r D.A D.v (2^D.v) D.b) j):
    s5 D out m inc' z (.multiplicity .out)=List.replicate (2^D.v) true:=by
  have h:=patch_at numSlot numBack num_left (s4 D out m inc') (GridNumericGuard.output z D.w D.globalN (D.rad 0) D.total D.quota).stk (.caps (.src .g))
  change s5 D out m inc' z (.multiplicity .out)=z (.src .g) at h
  rw [h,hz];rfl
theorem s5_dense (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool)
    (z:SampleT0Caps.Bank d→List Bool):
    s5 D out m inc' z (.classPart (denseKey d))=ClassDense.denseTable (reverseRad D.rad) D.res D.req D.v:=by
  change s1 D out (.classPart (denseKey d))=_
  exact s1_dense D out
theorem s5_restricted (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool)
    (z:SampleT0Caps.Bank d→List Bool):
    s5 D out m inc' z (.restricted (.child .out))=inc':=by
  change s4 D out m inc' (.restricted (.child .out))=inc'
  exact patch_at resSlot resBack res_left (s3 D out m) (SampleRestrictedIncidence.owners (Recount.recountWire D.req) D.res [] [] inc') (.child .out)
theorem s5_queue (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool) (z:SampleT0Caps.Bank d→List Bool):
    s5 D out m inc' z .queue=out:=by
  change s1 D out .queue=out;exact s1_queue D out
theorem s5_group_blank (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool)
    (z:SampleT0Caps.Bank d→List Bool) (j:WeightedGroupProvision.Bank d (a d)):
    s5 D out m inc' z (.group j)=[]:=rfl

def groupWords (D:Data d) (inc':List Bool):WeightedGroupProvision.Source d→List Bool
 | .axis i=>List.replicate (D.rad i) false
 | .count i=>List.replicate (D.b i) true
 | .B=>bits D.w (GridPrep.sampleB D.b D.r D.globalN)
 | .RT=>bits D.w (GridPrep.sampleRT D.b (D.rad 0) D.r)
 | .zero=>bits D.w 0 | .one=>bits D.w 1
 | .dense=>ClassDense.denseTable (reverseRad D.rad) D.res D.req D.v
 | .incidence=>inc'
 | .C=>List.replicate D.C true
 | .quota=>List.replicate D.quota true
 | .residual=>List.replicate D.r true
 | .mult=>List.replicate (2^D.v) true

theorem s5_group_source (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool)
    (z:SampleT0Caps.Bank d→List Bool) (hm:m .level=List.replicate D.v true)
    (hz:∀j,z (.src j)=SampleT0Caps.seeded (SampleT0Caps.sourceWords D.r D.A D.v (2^D.v) D.b) j)
    (hQ:0<D.quota) (hquota:z (.child (SampleT0.quotaKey d))=List.replicate D.quota true):
    ∀j,s5 D out m inc' z (groupSlot (.source j))=groupWords D inc' j:=by
  obtain ⟨hB,hRT⟩:=s5_B_RT D out m inc' z hQ
  intro j;cases j with
  | axis i=>rw [groupSlot,s5_shape_at];simp [Data.shape,Data.src,rawWords,SampleShapeWords.bit,groupWords]
  | count i=>rw [groupSlot,s5_shape_at];simp [Data.shape,Data.src,rawWords,SampleShapeWords.bit,groupWords]
  | residual=>rw [groupSlot,s5_shape_at];simp [Data.shape,Data.src,rawWords,SampleShapeWords.bit,groupWords]
  | B=>exact hB
  | RT=>exact hRT
  | quota=>exact s5_quota D out m inc' z hquota
  | mult=>exact s5_mult D out m inc' z hz
  | dense=>exact s5_dense D out m inc' z
  | incidence=>exact s5_restricted D out m inc' z
  | _=>rw [groupSlot,s5_src D out m inc' z hm hz];rfl

theorem s5_group_ready (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool)
    (z:SampleT0Caps.Bank d→List Bool) (hm:m .level=List.replicate D.v true)
    (hz:∀j,z (.src j)=SampleT0Caps.seeded (SampleT0Caps.sourceWords D.r D.A D.v (2^D.v) D.b) j)
    (hQ:0<D.quota) (hquota:z (.child (SampleT0.quotaKey d))=List.replicate D.quota true):
    ∀j,s5 D out m inc' z (groupSlot j)=(WeightedGroupProvision.input (a:=a d) (groupWords D inc') out).stk j:=by
  intro j;cases j with
  | source j=>exact s5_group_source D out m inc' z hm hz hQ hquota j
  | work=>rfl
  | group j=>by_cases he:j=WeightedGroupProvision.queue
             · subst j;simpa [groupSlot,WeightedGroupProvision.input,WeightedGroupProvision.parked,WeightedGroupProvision.owners] using s5_queue D out m inc' z
             · rw [groupSlot,ite_eq_right he,s5_group_blank]
               simp [WeightedGroupProvision.input,WeightedGroupProvision.owners,WeightedGroupProvision.parked,he]

def groupState (s:Bank d→List Bool) (src:WeightedGroupProvision.Source d→List Bool) (out:List Bool):Bank d→List Bool:=
  patch groupSlot groupBack s (WeightedGroupProvision.owners src (WeightedGroupProvision.parked out))

theorem final_src (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool)
    (z:SampleT0Caps.Bank d→List Bool) (hm:m .level=List.replicate D.v true)
    (hz:∀j,z (.src j)=SampleT0Caps.seeded (SampleT0Caps.sourceWords D.r D.A D.v (2^D.v) D.b) j)
    (new:List Bool) (j:Source d):
    groupState (s5 D out m inc' z) (groupWords D inc') new (.source j)=D.src j:=by
  cases j <;> simp [groupState,patch,groupBack,groupSlot,WeightedGroupProvision.owners,groupWords,s5_src D out m inc' z hm hz,Data.src,rawWords]
theorem final_queue (s:Bank d→List Bool) (src:WeightedGroupProvision.Source d→List Bool) (new:List Bool):
    groupState s src new .queue=new:=by
  have hp:=patch_at groupSlot groupBack group_left s (WeightedGroupProvision.owners src (WeightedGroupProvision.parked new)) (.group WeightedGroupProvision.queue)
  simpa [groupState,groupSlot,WeightedGroupProvision.owners,WeightedGroupProvision.parked] using hp
end
end SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
