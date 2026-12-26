module
public import SharpSparseBases.AlgorithmMachineClassDense
public import SharpSparseBases.AlgorithmMachineTrialEvaluateSource
public import SharpSparseBases.AlgorithmSingleCandidate
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ClassDense
open SharpSparseBases.Algorithm
open WeightedGreedy
open LocalOdometer (initialState capacity)
open scoped BigOperators

theorem digitMask_length {K:ℕ} (r:Fin K→ℕ) (x:∀i,Fin (r i)):
    (SingleMaskEnum.digitMask r x).length=(List.ofFn r).sum := by
  unfold SingleMaskEnum.digitMask
  rw [List.length_flatten,List.map_reverse,List.sum_reverse,List.map_ofFn]
  congr 1
  congr 1
  funext i
  change (AxisOneHot.oneHot (x i).val (r i-(x i).val-1)).length=r i
  rw [AxisOneHot.oneHot_length]
  have hi: (x i).val<r i:=(x i).isLt
  omega

theorem allMasks_length {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (box:List Bool)
    (hb:box∈SingleMaskEnum.allMasks r):box.length=(List.ofFn r).sum := by
  obtain ⟨x,rfl⟩:=(SingleMaskEnum.allMasks_exact r hr box).mp hb
  exact digitMask_length r x

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

theorem residual_single_count (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c) (remaining:Finset (Fin C)) (p:GridCell (Fin R) (Fin N) Z):
    MaskCount.ones (TrialEvaluate.servedMask (Recount.sourceRow order (singleBox p)) (Bitmap.mask remaining)
      (Recount.sourceRequests order incidence))=(Marks (restrictRemaining E remaining) p).card := by
  let t:=singleTrial (restrictRemaining E remaining) (fun _=>0) 0 p
  have hm (F:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (c:Fin C):
      c∈Marks F p↔p∈F c:=by
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hmark:∀c,c∈t.marks↔c∈remaining ∧ boxCovers E t.box c := by
    intro c
    change c∈Marks (restrictRemaining E remaining) p↔c∈remaining ∧ boxCovers E (singleBox p) c
    rw [hm]
    have hcover:=singleTrial_marks_exact E (fun _=>0) 0 p c
    change c∈Marks E p↔_ at hcover
    rw [hm] at hcover
    rw [←hcover]
    by_cases h:c∈remaining <;> simp [restrictRemaining,h]
  have he:=TrialEvaluate.source_served order ho E incidence hinc remaining t hmark
  have hnew:newlyServed remaining t=Marks (restrictRemaining E remaining) p:=by
    ext c
    simp only [newlyServed,Finset.mem_inter]
    change (c∈remaining ∧ c∈Marks (restrictRemaining E remaining) p) ↔ _
    rw [hm]
    by_cases h:c∈remaining
    · simp [h]
    · have H:¬ c∈Marks (restrictRemaining E remaining) p:=by rw [hm];simp [restrictRemaining,h]
      simp [h,restrictRemaining]
  change MaskCount.ones (TrialEvaluate.servedMask (Recount.sourceRow order t.box) (Bitmap.mask remaining)
    (Recount.sourceRequests order incidence))=_
  rw [he,hnew,MaskCount.ones_mask]

theorem class_interval_iff {X Y:Type} [Fintype X] [DecidableEq Y] (E:X→Finset Y) (p:Y) (v:ℕ):
    p∈dyadicClass E v ↔ 2^v≤(Marks E p).card ∧ (Marks E p).card<2^(v+1) := by
  constructor
  · exact dyadicClass_card_bounds E v
  · intro h
    have hp:0<2^v:=by positivity
    have hc:0<(Marks E p).card:=by omega
    have he:Nat.log 2 (Marks E p).card=v:=by
      have h1:=Nat.pow_log_le_self 2 hc.ne'
      have h2:=Nat.lt_pow_succ_log_self (by decide : 1<2) (Marks E p).card
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl|hl
      · have hpow:2^(Nat.log 2 (Marks E p).card+1)≤2^v:=Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have hpow:2^(v+1)≤2^Nat.log 2 (Marks E p).card:=Nat.pow_le_pow_right (by decide) (by omega)
        omega
    exact Finset.mem_filter.mpr ⟨(mem_MarkedCells_iff E p).mpr (Finset.card_pos.mp hc),he⟩

theorem source_classBit (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c) (remaining:Finset (Fin C)) (p:GridCell (Fin R) (Fin N) Z) (v:ℕ):
    ClassList.classBit (Recount.sourceRow order (singleBox p)) (Bitmap.mask remaining)
      (Recount.sourceRequests order incidence) v=decide (p∈dyadicClass (restrictRemaining E remaining) v) := by
  unfold ClassList.classBit
  rw [residual_single_count order ho E incidence hinc remaining p]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (class_interval_iff _ _ _).symm

theorem dense_at_rank {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (x:∀i,Fin (r i))
    (residual:List Bool) (requests:List Recount.Request) (target:ℕ):
    (denseTable r residual requests target)[LocalOdometer.rank (LocalOdometer.digitState r x)]?=
      some (ClassList.classBit (SingleMaskEnum.digitMask r x) residual requests target) := by
  let t:=LocalOdometer.digitState r x
  let n:=LocalOdometer.rank t
  have hcap:LocalOdometer.capacity t=LocalOdometer.capacity (initialState r):=
    LocalOdometer.capacity_congr _ _ (fun j=>by rw [LocalOdometer.digitState_radix,LocalOdometer.initial_radix r hr])
  have hn:n<capacity (initialState r):=by rw [←hcap];exact LocalOdometer.rank_lt_capacity t
  have hx:∀j,((LocalOdometer.iterate (initialState r) n).1 j).length=(x j).val:=by
    intro j
    have H:=LocalOdometer.rank_digits (LocalOdometer.iterate (initialState r) n) t
      (fun j=>by rw [LocalOdometer.iterate_radix,LocalOdometer.initial_radix r hr,LocalOdometer.digitState_radix])
      (LocalOdometer.iterate_rank r n hn) j
    simpa [t,LocalOdometer.digitState] using H
  have hm:=SingleMaskEnum.maskAt_digits r hr n x hx
  change (denseTable r residual requests target)[n]?=_
  simp [denseTable,SingleMaskEnum.allMasks,hn,hm]


open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
def inputSize (U w L target:ℕ) (requests:List Recount.Request) (residual:List Bool):ℕ:=
  U+1+target+TrialEvaluate.size w L residual.length (Recount.recountWire requests).length
    (WeightScan.rawWeights w (CellClassify.zeroWeights L)).length 0

set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
theorem dense_input_bound {K:ℕ} (r:Fin K→ℕ) (U w L target:ℕ) (hU:∀i,r i≤U)
    (requests:List Recount.Request) (residual:List Bool):
    Bounded (cfg (some (.gen (.mask (CellMask.firstPhase K)))) none (initialState r) [false] []
      (TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights L) requests residual) target).stk
      (inputSize U w L target requests residual):=by
  intro k
  cases k with
  | gen b=>
    have h:=SingleMaskEnum.input_bound r U hU b
    exact h.trans (by unfold inputSize;omega)
  | scan b=>cases b with
    | child b=>cases b with
      | eval b=>
        have h:=TrialEvaluate.input_bound w 1 [] [] residual (CellClassify.zeroWeights L) requests b
        have hle:TrialEvaluate.size w ([]:List Bool).length residual.length (Recount.recountWire requests).length
          (WeightScan.rawWeights w (CellClassify.zeroWeights L)).length ([]:List Bool).length ≤ inputSize U w L target requests residual:=by
          unfold inputSize
          unfold TrialEvaluate.size
          simp
          omega
        exact h.trans hle
      | load b=>cases b <;> simp [cfg,owners,ClassList.owners,CellClassify.owners]
      | classify b=>cases b <;> simp [cfg,owners,ClassList.owners,CellClassify.owners]
    | target=>simp [cfg,owners,ClassList.owners,LevelMatch.tok,inputSize];omega
    | _=>simp [cfg,owners,ClassList.owners]

def ordinaryClock (K U L C w target:ℕ) (requests:List Recount.Request) (residual:List Bool):ℕ:=
  let n:=clock K U L C w target requests residual
  n*(1+4*(2*(inputSize U w L target requests residual+4*n)+3))

theorem encoded_dense_one_tape {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U w L target:ℕ) (hU:∀i,r i≤U) (hK:0<K)
    (residual:List Bool) (requests:List Recount.Request)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<L) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w) (hl:∀box∈SingleMaskEnum.allMasks r,box.length=L):
    let C:=capacity (initialState r)
    let static:=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights L) requests residual
    ∃z:TapeCfg (@Alphabet K) (Phase K) Register,∃t≤ordinaryClock K U L C w target requests residual,
      TrCfg (cfg none (some false) (LocalOdometer.iterate (initialState r) C) [] (denseTable r residual requests target) static target) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputSize U w L target requests residual)
        (cfg (some (.gen (.mask (CellMask.firstPhase K)))) none (initialState r) [false] [] static target)) z:=by
  intro C static
  obtain ⟨n,hn,ht⟩:=encoded_dense r hr U w L target hU hK residual requests ha hres hw hc hl
  have hb:=dense_input_bound r U w L target hU requests residual
  obtain ⟨z,t,hclock,hrel,hrun⟩:=translate_run machine ht (packedTape_related _ _ hb) _ 4 hb stack_calls
  refine ⟨z,t,hclock.trans ?_,hrel,hrun⟩
  unfold ordinaryClock
  change n≤clock K U L C w target requests residual at hn
  exact Nat.mul_le_mul hn (by omega)


theorem oneHot_ofFn {n:ℕ} (x:Fin n):
    AxisOneHot.oneHot x.val (n-x.val-1)=List.ofFn (fun y:Fin n=>decide (y=x)) := by
  induction n with
  | zero=>exact Fin.elim0 x
  | succ n ih=>
    refine Fin.cases ?_ (fun y=>?_) x
    · rw [List.ofFn_succ]
      simp [AxisOneHot.oneHot,List.ofFn_const]
    · rw [List.ofFn_succ]
      have he:n+1-(y.val+1)-1=n-y.val-1:=by omega
      have H:(0:Fin (n+1))≠y.succ:=by intro e;have hh:=congrArg Fin.val e;simp at hh
      simp only [Fin.val_succ,he,H,decide_false,Fin.succ_inj]
      rw [←ih y]
      simp [AxisOneHot.oneHot,List.replicate_succ,List.append_assoc]

def blockOrder {K:ℕ} {A:Type} (r:Fin K→ℕ) (labels:∀i,Fin (r i)→A):List A:=
  (List.ofFn fun i=>List.ofFn (labels i)).reverse.flatten

theorem digitMask_blockOrder {K:ℕ} {A:Type} (r:Fin K→ℕ) (labels:∀i,Fin (r i)→A)
    (x:∀i,Fin (r i)) (P:A→Bool) (h:∀ i y,P (labels i y)=decide (y=x i)):
    SingleMaskEnum.digitMask r x=(blockOrder r labels).map P := by
  unfold SingleMaskEnum.digitMask blockOrder
  rw [List.map_flatten,List.map_reverse,List.map_ofFn]
  congr 2
  congr 1
  funext i
  change AxisOneHot.oneHot (x i).val (r i-(x i).val-1)=(List.ofFn (labels i)).map P
  rw [oneHot_ofFn,List.map_ofFn]
  congr 1
  funext y
  exact (h i y).symm

theorem source_dense_at_rank {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (x:∀i,Fin (r i))
    (labels:∀i,Fin (r i)→Recount.Label R N Z) (ho:∀q,q∈blockOrder r labels)
    (p:GridCell (Fin R) (Fin N) Z)
    (hlabel:∀i y,Recount.labelHit (singleBox p) (labels i y)=decide (y=x i))
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c a,a∈incidence c↔a∈E c) (remaining:Finset (Fin C)) (target:ℕ):
    (denseTable r (Bitmap.mask remaining) (Recount.sourceRequests (blockOrder r labels) incidence) target)[LocalOdometer.rank (LocalOdometer.digitState r x)]?=
      some (decide (p∈dyadicClass (restrictRemaining E remaining) target)) := by
  rw [dense_at_rank r hr x]
  have H:=digitMask_blockOrder r labels x (Recount.labelHit (singleBox p)) hlabel
  rw [H]
  exact congrArg some (source_classBit (blockOrder r labels) ho E incidence hinc remaining p target)

end SharpSparseBases.Algorithm.Binary.ClassDense
