module
public import SharpSparseBases.AlgorithmMachineClassRawQuery
public import SharpSparseBases.AlgorithmMachineClassRawTape
public import SharpSparseBases.AlgorithmMachineClassGridDenseAxes
public import SharpSparseBases.AlgorithmMachineWordNonzero
import Mathlib.Tactic
/-! Actual sample class query followed by a preserving nonzero scan.
This is the mandatory early source guard: unary 2^v is computed only
when the actual F table is nonempty, which implies 2^v≤remaining.card. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleClassGuard
open Turing StackLinker CountedStackCompiler ConditionalTM2 SharpSparseBases.Algorithm
variable {d:ℕ}
inductive Bank (d:ℕ) | cls (k:ClassRawQuery.Bank (d+2)) | saved
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (d:ℕ) (_:Bank d):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase (d:ℕ) | cls (p:ClassRawQuery.Phase (d+2)) | scan (p:WordNonzero.Phase) | done
deriving DecidableEq,Repr
instance:Inhabited (Phase d):=⟨.done⟩
abbrev Cfg (d:ℕ):=TM2.Cfg (Alphabet d) (Phase d) Reg
abbrev Stmt (d:ℕ):=TM2.Stmt (Alphabet d) (Phase d) Reg
def denseKey (d:ℕ):Bank d:=.cls (ClassRawQuery.denseKey (d+2))
def classLayout (d:ℕ):Layout (ClassRawQuery.Alphabet (d+2)) (Alphabet d):=
 ⟨⟨Bank.cls,fun _ _ e=>Bank.cls.inj e⟩,fun _=>Equiv.refl Bool⟩
def scanSlot:WordNonzero.Bank→Bank d
 | .word=>denseKey d | .saved=>.saved
def scanLayout (d:ℕ):Layout WordNonzero.Alphabet (Alphabet d):=
 ⟨⟨scanSlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase d→Stmt d
 | .cls p=>relocate (classLayout d) Phase.cls (fun _=>.scan (.scan false)) (ClassRawQuery.machine p)
 | .scan p=>relocate (scanLayout d) Phase.scan (fun _=>.done) (WordNonzero.machine p)
 | .done=>.halt
def input (rad:Fin (d+2)→ℕ) (w v:ℕ) (req:List Recount.Request) (res:List Bool):Cfg d:=
 ⟨some (.cls (.prep (.copy (.read true)))),none,fun
   | .cls k=>(ClassRawQuery.input rad w v req res).stk k | .saved=>[]⟩
theorem stack_calls (p:Phase d):stackCalls (machine p)≤4:=by
 cases p with
 | cls p=>rw [machine,relocate_calls];exact ClassRawQuery.stack_calls p
 | scan p=>rw [machine,relocate_calls];exact (WordNonzero.stack_calls p).trans (by omega)
 | done=>simp [machine,stackCalls]
theorem encoded_query_guard (rad:Fin (d+2)→ℕ) (hr:∀i,0<rad i) (U w v:ℕ)
    (hU:∀i,rad i≤U) (req:List Recount.Request) (res:List Bool)
    (ha:∀q∈req,∀c∈q,∀i ∈ c,i<(List.ofFn rad).sum) (hres:req.length=res.length)
    (hw:0<w) (hc:res.length<2^w):
    let F:=ClassDense.denseTable rad res req v
    ∃n≤ClassRawStatic.price rad w+ClassRawQuery.copyPrice rad 0+1+
      ClassDense.clock (d+2) U (List.ofFn rad).sum (LocalOdometer.capacity (LocalOdometer.initialState rad)) w v req res+1+
      2*F.length+4,∃z,Ticks (TM2.step machine) n (input rad w v req res) ⟨none,some (F.any id),z⟩ ∧
      z (denseKey d)=F ∧ (∀i,z (.cls (.radix i))=List.replicate (rad i-1) false) ∧
      (∀i,z (.cls (.axis i))=List.replicate (rad i) true) ∧
      (∀f,z (.cls (.static f))=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights (List.ofFn rad).sum) req res f) ∧
      z (.cls .target)=LevelMatch.tok v:=by
  intro F
  obtain ⟨n,hn,a,hA,hOut,hRad,hAxis,hStatic,hTarget⟩:=ClassRawQuery.encoded_query rad hr U w v hU (by omega) req res ha hres hw hc
  obtain ⟨s,hS,hSP,hSF⟩:=halt_to_next (classLayout d) Phase.cls (fun _=>.scan (.scan false))
    ClassRawQuery.machine machine (fun _=>rfl) hA (b:=input rad w v req res) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id];rfl⟩
  have hs:s (denseKey d)=F:=by
    have H:=congrFun hSP (ClassRawQuery.denseKey (d+2));change List.map id _=_ at H;rw [List.map_id,hOut] at H;exact H
  obtain ⟨z,hZ,hZP,hZF⟩:=halt_to_next (scanLayout d) Phase.scan (fun _=>.done)
    WordNonzero.machine machine (fun _=>rfl) (WordNonzero.encoded F (some false))
    (b:=⟨some (.scan (.scan false)),some false,s⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id];cases k with
      | word=>exact hs
      | saved=>exact hSF _ (by intro k e;cases e)⟩
  have hStop:Ticks (TM2.step machine) 1 (⟨some .done,some (F.any id),z⟩:Cfg d)
    ⟨none,some (F.any id),z⟩:=ticks_one rfl
  refine ⟨_,?_,z,ticks_join (ticks_join hS hZ) hStop,?_,?_,?_,?_,?_⟩
  · omega
  · have H:=congrFun hZP .word;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  · intro i
    have H:=congrFun hSP (.radix i);change List.map id _=_ at H;rw [List.map_id,hRad] at H
    exact (hZF _ (by intro k e;cases k <;> cases e)).trans H
  · intro i
    have H:=congrFun hSP (.axis i);change List.map id _=_ at H;rw [List.map_id,hAxis] at H
    exact (hZF _ (by intro k e;cases k <;> cases e)).trans H
  · intro f
    have H:=congrFun hSP (.static f);change List.map id _=_ at H;rw [List.map_id,hStatic] at H
    exact (hZF _ (by intro k e;cases k <;> cases e)).trans H
  · have H:=congrFun hSP .target;change List.map id _=_ at H;rw [List.map_id,hTarget] at H
    exact (hZF _ (by intro k e;cases k <;> cases e)).trans H
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem dense_nonempty {b:Fin d→ℕ} (rz:∀i,Z i≃Fin (b i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)):
    (LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) rz (Equiv.refl _) F)
      (LocalGridMembership.dims d R N b)).any id=decide F.Nonempty:=by
  let B:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) rz (Equiv.refl _) F)
      (LocalGridMembership.dims d R N b)
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx,hx'⟩
    change x=true at hx'
    subst x
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hx
    have he:B.length=(LocalGridMembership.dims d R N b).prod:=by simp [B,LocalDense.table,LocalDense.keys_length]
    obtain ⟨p,hp⟩:=ClassGridDenseAxes.cellAddress_surj (R:=R) (N:=N) rz ⟨i.val,he ▸ i.isLt⟩
    have hh:=congrArg Fin.val hp
    have H:=LocalDense.table_at (LocalGridMembership.predicate (Equiv.refl _) rz (Equiv.refl _) F) _ _
      (LocalGridMembership.key_valid (Equiv.refl _) rz (Equiv.refl _) p)
    rw [LocalGridMembership.predicate_exact] at H
    change B[(ClassGridDenseAxes.cellAddress rz p).val]?=some (decide (p∈F)) at H
    rw [hh,List.getElem?_eq_getElem i.isLt] at H
    exact ⟨p,of_decide_eq_true (Option.some.inj (H.symm.trans (congrArg some hi)))⟩
  · intro h
    obtain ⟨p,hp⟩:=h
    refine ⟨true,?_,rfl⟩
    have H:=LocalDense.table_at (LocalGridMembership.predicate (Equiv.refl _) rz (Equiv.refl _) F) _ _
      (LocalGridMembership.key_valid (Equiv.refl _) rz (Equiv.refl _) p)
    rw [LocalGridMembership.predicate_exact] at H
    change B[(ClassGridDenseAxes.cellAddress rz p).val]?=some (decide (p∈F)) at H
    simp only [hp,decide_true] at H
    exact List.mem_of_getElem? H
omit [∀i,Fintype (Z i)] in
theorem multiplicity_bound (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (r:Finset (Fin C)) (v:ℕ)
    (h:(dyadicClass (restrictRemaining E r) v).Nonempty):2^v≤r.card:=by
  obtain ⟨p,hp⟩:=h
  have H:Marks (restrictRemaining E r) p⊆r:=by
    intro c hc
    unfold Marks restrictRemaining at hc
    have hh: p∈(if c∈r then E c else ∅):=(Finset.mem_filter.mp hc).2
    by_contra hn
    simp [hn] at hh
  exact (dyadicClass_card_bounds (restrictRemaining E r) v hp).1.trans (Finset.card_le_card H)
end SharpSparseBases.Algorithm.Binary.SampleClassGuard
