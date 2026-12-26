module
public import SharpSparseBases.AlgorithmMachinePenaltyFlag
public import SharpSparseBases.AlgorithmMachineBitmap
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PenaltyFlag
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
theorem mask_overlap {C:ℕ} (A D:Finset (Fin C)):
    overlap (Bitmap.mask A) (Bitmap.mask D)=decide (¬Disjoint A D) :=by
  apply Bool.eq_iff_iff.mpr
  simp only [overlap,List.any_eq_true,decide_eq_true_eq,id_eq]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,hi,h⟩:=List.mem_iff_getElem.mp hz
    simp [Bitmap.mask] at hi
    have he:((List.zipWith (·&&·) (Bitmap.mask A) (Bitmap.mask D))[i])=true:=h
    rw [List.getElem_zipWith] at he
    simp [Bitmap.mask] at he
    intro hd
    exact Finset.disjoint_left.mp hd he.1 he.2
  · intro h
    have hh:∃ c,c∈A ∧ c∈D:=by simpa [Finset.disjoint_left] using h
    obtain ⟨c,hA,hD⟩:=hh
    refine ⟨true,?_,rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨c.val,by simp [Bitmap.mask],?_⟩
    rw [List.getElem_zipWith]
    simp [Bitmap.mask,hA,hD]
theorem encoded_source {C:ℕ} (i j:ℕ) (A D:Finset (Fin C)):
    ∃ n ≤ i+j+2*C+5,Ticks (TM2.step machine) n (input i j (Bitmap.mask A) (Bitmap.mask D))
      (output (decide (i<j ∧ ¬Disjoint A D))) :=by
  obtain ⟨n,hn,h⟩:=encoded i j (Bitmap.mask A) (Bitmap.mask D) (by simp [Bitmap.mask])
  rw [Bitmap.mask_length] at hn
  rw [mask_overlap] at h
  have he:(decide (i<j) &&decide (¬Disjoint A D))=decide (i<j ∧ ¬Disjoint A D):=by
    by_cases h₁:i<j <;> by_cases h₂:Disjoint A D <;> simp [h₁,h₂]
  rw [he] at h
  exact ⟨n,hn,h⟩
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def clock (i j C:ℕ):ℕ:=let t:=i+j+2*C+5;t*(1+1*(2*(i+j+C+t*1)+3))
theorem input_bound (i j:ℕ) (a d:List Bool) (h:a.length=d.length):
    Bounded (input i j a d).stk (i+j+a.length):=by
  intro k;cases k <;> simp [input,cfg,owners,h] <;> omega
theorem encoded_source_one_tape_related {C:ℕ} (i j:ℕ) (A D:Finset (Fin C))
    (initial:TapeCfg Alphabet Phase Register) (hInitial:TrCfg (input i j (Bitmap.mask A) (Bitmap.mask D)) initial):
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤clock i j C,
      TrCfg (output (decide (i<j ∧ ¬Disjoint A D))) z ∧
      Ticks (TM1.step (tr machine)) t initial z :=by
  obtain ⟨n,hn,h⟩:=encoded_source i j A D
  have hb:Bounded (input i j (Bitmap.mask A) (Bitmap.mask D)).stk (i+j+C):=by
    simpa [Bitmap.mask_length] using input_bound i j (Bitmap.mask A) (Bitmap.mask D) (by simp [Bitmap.mask_length])
  obtain ⟨z,t,ht,hr,hs⟩:=translate_run machine h hInitial _ 1 hb stack_calls
  exact ⟨z,t,ht.trans (by unfold clock;dsimp only;gcongr),hr,hs⟩
end SharpSparseBases.Algorithm.Binary.PenaltyFlag
