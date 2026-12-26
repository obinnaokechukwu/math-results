module
public import SharpSparseBases.AlgorithmMachineSampleGroupAttemptStages
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
open Turing StackLinker CountedStackCompiler
noncomputable section
/-- Proof-only input view; no unbounded numeric values enter finite control. -/
structure Data (d:ℕ) where
  rad:Fin (d+2)→ℕ
  b:Fin d→ℕ
  w:ℕ
  globalN:ℕ
  A:ℕ
  v:ℕ
  C:ℕ
  r:ℕ
  req:List Recount.Request
  res:List Bool
variable {d:ℕ}
def Data.src (D:Data d):Source d→List Bool:=
  rawWords D.rad D.b D.w D.globalN D.A D.v D.C D.r D.req D.res
def Data.shape (D:Data d):SampleShapeWords.Field d→List Bool
 | .axis i=>D.src (.axis i) | .count i=>D.src (.count i) | .residual=>D.src .residualCount
def Data.total (D:Data d):ℕ:=GridPrep.sampleT D.b D.r
def Data.quota (D:Data d):ℕ:=WeightedGroup.quota D.b D.r D.A D.v
def s1 (D:Data d) (out:List Bool):Bank d→List Bool:=
  clsState D.src out D.rad D.w D.v D.req D.res
def s2 (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool):Bank d→List Bool:=
  multState (s1 D out) m
def s3 (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool):Bank d→List Bool:=
  shapeState (s2 D out m) D.shape
def s4 (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool):Bank d→List Bool:=
  resState (s3 D out m) (Recount.recountWire D.req) D.res inc'
def s5 (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool)
    (z:SampleT0Caps.Bank d→List Bool):Bank d→List Bool:=
  numState (s4 D out m inc') z D.w D.globalN (D.rad 0) D.total D.quota

theorem s1_src (D:Data d) (out:List Bool) (j:Source d):s1 D out (.source j)=D.src j:=
  cls_source D.rad D.b D.w D.globalN D.A D.v D.C D.r D.req D.res out j
theorem s1_queue (D:Data d) (out:List Bool):s1 D out .queue=out:=by
  simp [s1,clsState,patch,clsSlot,clsBack,owners]
theorem s1_dense (D:Data d) (out:List Bool):s1 D out (.classPart (denseKey d))=
    ClassDense.denseTable (reverseRad D.rad) D.res D.req D.v:=class_dense _ _ _ _ _ _ _
theorem s1_mult_ready (D:Data d) (out:List Bool):
    ∀j,s1 D out (multSlot j)=(SampleMultiplicity.input D.v).stk j:=by
  intro j
  cases j with
  | level=>rw [multSlot,s1_src];rfl
  | _=>rfl

theorem s2_src (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool)
    (hm:m .level=List.replicate D.v true) (j:Source d):s2 D out m (.source j)=D.src j:=by
  cases j <;> simp [s2,multState,patch,multBack,multSlot,s1_src,hm,Data.src,rawWords]
theorem s2_shape_ready (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool)
    (hm:m .level=List.replicate D.v true):
    ∀j,s2 D out m (shapeSlot j)=(SampleShapeWords.input D.shape).stk j:=by
  intro j
  cases j with
  | src j=>cases j with
    | axis i=>rw [shapeSlot,s2_src D out m hm];rfl
    | count i=>rw [shapeSlot,s2_src D out m hm];rfl
    | residual=>rw [shapeSlot,s2_src D out m hm];rfl
  | out j=>simp [shapeSlot,s2,multState,patch,multBack,multSlot,s1,clsState,clsBack,clsSlot,owners,SampleShapeWords.input,SampleShapeWords.owners]
  | saved=>rfl
theorem s3_src (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool)
    (hm:m .level=List.replicate D.v true) (j:Source d):s3 D out m (.source j)=D.src j:=by
  cases j <;> simp [s3,shapeState,patch,shapeBack,shapeSlot,SampleShapeWords.owners,Data.shape,s2_src D out m hm]
theorem s3_shape_at (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (j:SampleShapeWords.Field d):
    s3 D out m (.shape (.out j))=List.replicate (D.shape j).length (SampleShapeWords.bit j):=by
  have h:=patch_at shapeSlot shapeBack shape_left (s2 D out m) (SampleShapeWords.owners D.shape (Fintype.card (SampleShapeWords.Field d))) (.out j)
  change s3 D out m (.shape (.out j))=_ at h
  rw [h]
  exact ite_eq_left ((PivotAllFanout.destIndex _).symm j).isLt
theorem s3_res_ready (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool)
    (hm:m .level=List.replicate D.v true):
    ∀j,s3 D out m (resSlot j)=(SampleRestrictedIncidence.input (Recount.recountWire D.req) D.res).stk j:=by
  intro j;cases j with
  | incidence=>rw [resSlot,s3_src D out m hm];rfl
  | residual=>rw [resSlot,s3_src D out m hm];rfl
  | child j=>cases j <;> rfl
  | _=>rfl
theorem s4_src (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool)
    (hm:m .level=List.replicate D.v true) (j:Source d):
    s4 D out m inc' (.source j)=D.src j:=by
  cases j <;> simp [s4,resState,patch,resSlot,resBack,SampleRestrictedIncidence.owners,s3_src D out m hm,Data.src,rawWords]
theorem s4_shape_at (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool) (j:SampleShapeWords.Field d):
    s4 D out m inc' (.shape (.out j))=List.replicate (D.shape j).length (SampleShapeWords.bit j):=by
  change s3 D out m (.shape (.out j))=_
  exact s3_shape_at D out m j
theorem s4_mult (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool):
    s4 D out m inc' (.multiplicity .out)=m .out:=by
  change s2 D out m (.multiplicity .out)=m .out
  exact patch_at multSlot multBack mult_left (s1 D out) m .out

theorem s4_num_ready (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool)
    (hm:m .level=List.replicate D.v true) (hMult:m .out=List.replicate (2^D.v) true):
    ∀j,s4 D out m inc' (numSlot j)=(GridNumericGuard.initial D.w D.globalN (D.rad 0) D.r D.A D.v D.b).stk j:=by
  intro j
  cases j with
  | N=>rw [numSlot,s4_src D out m inc' hm];rfl
  | zero=>rw [numSlot,s4_src D out m inc' hm];rfl
  | one=>rw [numSlot,s4_src D out m inc' hm];rfl
  | R=>rw [numSlot,s4_shape_at];simp [Data.shape,Data.src,rawWords,SampleShapeWords.bit];rfl
  | caps j=>cases j with
    | src j=>cases j with
      | g=>rw [numSlot,s4_mult,hMult];rfl
      | thirtytwo=>rfl
      | _=>rw [numSlot,s4_src D out m inc' hm];rfl
    | _=>rfl
  | B j=>change []=(if (GridNumericGuard.bKey (d:=d) j).isSome then [] else []);split <;> rfl
  | RT j=>change []=(if (GridNumericGuard.rtKey (d:=d) j).isSome then [] else []);split <;> rfl

theorem s5_src (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool)
    (z:SampleT0Caps.Bank d→List Bool) (hm:m .level=List.replicate D.v true)
    (hz:∀j,z (.src j)=SampleT0Caps.seeded (SampleT0Caps.sourceWords D.r D.A D.v (2^D.v) D.b) j)
    (j:Source d):s5 D out m inc' z (.source j)=D.src j:=by
  cases j <;> simp [s5,numState,patch,numSlot,numBack,GridNumericGuard.output,GridNumericGuard.cfg,GridNumericGuard.frame,
    hz,SampleT0Caps.seeded,SampleT0Caps.sourceWords,s4_src D out m inc' hm,Data.src,rawWords]
theorem s5_quota (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool)
    (z:SampleT0Caps.Bank d→List Bool) (hz:z (.child (SampleT0.quotaKey d))=List.replicate D.quota true):
    s5 D out m inc' z (.numeric (GridNumericGuard.quota d))=List.replicate D.quota true:=by
  exact (patch_at numSlot numBack num_left (s4 D out m inc') (GridNumericGuard.output z D.w D.globalN (D.rad 0) D.total D.quota).stk (GridNumericGuard.quota d)).trans hz
theorem s5_B_RT (D:Data d) (out:List Bool) (m:SampleMultiplicity.Bank→List Bool) (inc':List Bool)
    (z:SampleT0Caps.Bank d→List Bool) (hQ:0<D.quota):
    s5 D out m inc' z (.numeric GridNumericGuard.Bword)=bits D.w (GridPrep.sampleB D.b D.r D.globalN) ∧
    s5 D out m inc' z (.numeric GridNumericGuard.RTword)=bits D.w (GridPrep.sampleRT D.b (D.rad 0) D.r):=by
  obtain ⟨hB,hRT⟩:=GridNumericGuard.output_B_RT z D.w D.globalN (D.rad 0) D.total D.quota hQ
  exact ⟨(patch_at numSlot numBack num_left (s4 D out m inc') _ GridNumericGuard.Bword).trans hB,
    (patch_at numSlot numBack num_left (s4 D out m inc') _ GridNumericGuard.RTword).trans hRT⟩
end
end SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
