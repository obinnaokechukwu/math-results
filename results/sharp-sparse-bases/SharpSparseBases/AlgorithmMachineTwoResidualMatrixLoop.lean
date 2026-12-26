module
public import SharpSparseBases.AlgorithmMachineTwoResidualMatrixCore

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoResidualMatrix
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
open TwoResidualRow (keep rowUnion)
theorem keep_sub (ms:List Bool) (bs:List (List Bool)) : ∀ b∈keep ms bs,b∈bs:=by
  induction ms generalizing bs with
  | nil=>simp [keep]
  | cons m ms ih=>
    cases bs with
    | nil=>simp [keep]
    | cons b bs=>
      cases m
      · intro z hz
        exact List.mem_cons_of_mem _ (ih bs z (by simpa [keep] using hz))
      · intro z hz
        simp [keep] at hz
        rcases hz with e|h
        · exact List.mem_cons.mpr (Or.inl e)
        · exact List.mem_cons_of_mem _ (ih bs z (by simpa [keep] using h))
theorem union_length (ms:List Bool) (bs:List (List Bool)) (N:ℕ)
    (hb:∀ b∈bs,b.length=N):
    (rowUnion (keep ms bs) (List.replicate N false)).length=N:=
  TwoResidualRow.rowUnion_length _ _ _ (by simp) (fun b h=>hb b (keep_sub ms bs b h))
def rowPrice (N C:ℕ):ℕ:=1+(2*C+3)+(2*N+3)+(C*(4*N+8)+2)+(N+2)
theorem one_row (rows mask:List Bool) (bs:List (List Bool)) (N:ℕ) (tail out revI:List Bool)
    (hm:mask.length=bs.length) (hb:∀ b∈bs,b.length=N):
    ∃ n≤rowPrice N mask.length,Ticks (TM2.step machine) n
      (cfg (some .head) (false::rows) mask [] (bs.flatten++tail) (List.replicate N false) [] out revI)
      (cfg (some .head) rows mask [] tail (List.replicate N false) []
         ((keep mask bs).flatten.reverse++out)
         ((rowUnion (keep mask bs) (List.replicate N false)).reverse++revI)):=by
  have h1:=start rows mask (bs.flatten++tail) (List.replicate N false) out revI
  have h2:=copy_mask rows mask (bs.flatten++tail) (List.replicate N false) out revI
  have h3:=copy_zero rows mask (bs.flatten++tail) (List.replicate N false) out revI
  obtain ⟨n,hn,h4⟩:=row_run rows mask bs N tail out revI hm hb
  have h5:=retire rows mask tail (List.replicate N false)
    (rowUnion (keep mask bs) (List.replicate N false))
    ((keep mask bs).flatten.reverse++out) revI
  rw [union_length mask bs N hb] at h5
  simp only [List.length_replicate] at h3
  refine ⟨1+(2*mask.length+3)+(2*N+3)+n+(N+2),?_,?_⟩
  · unfold rowPrice;omega
  · exact ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5
theorem finish (mask src width out revI:List Bool):
    Ticks (TM2.step machine) 2 (cfg (some .head) [] mask [] src width [] out revI)
      (cfg none [] mask [] src width [] out revI):=by
  have h:TM2.step machine (cfg (some .head) [] mask [] src width [] out revI)=some (cfg (some .done) [] mask [] src width [] out revI):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners]
  exact ticks_join (ticks_one h) (ticks_one rfl)
def compactM (mask:List Bool) (rs:List (List (List Bool))):List Bool:=
  rs.flatMap fun bs=>(keep mask bs).flatten
def compactI (N:ℕ) (mask:List Bool) (rs:List (List (List Bool))):List Bool:=
  rs.flatMap fun bs=>rowUnion (keep mask bs) (List.replicate N false)
theorem all_rows (rs:List (List (List Bool))) (mask:List Bool) (N:ℕ) (tail out revI:List Bool)
    (hm:∀ bs∈rs,mask.length=bs.length) (hb:∀ bs∈rs,∀ b∈bs,b.length=N):
    ∃ n≤rs.length*rowPrice N mask.length+2,Ticks (TM2.step machine) n
      (cfg (some .head) (List.replicate rs.length false) mask [] ((rs.flatMap List.flatten)++tail)
        (List.replicate N false) [] out revI)
      (cfg none [] mask [] tail (List.replicate N false) [] ((compactM mask rs).reverse++out)
        ((compactI N mask rs).reverse++revI)):=by
  induction rs generalizing out revI with
  | nil=>exact ⟨2,by simp,by simpa [compactM,compactI] using finish mask tail (List.replicate N false) out revI⟩
  | cons bs rs ih=>
    obtain ⟨n,hn,h1⟩:=one_row (List.replicate rs.length false) mask bs N ((rs.flatMap List.flatten)++tail) out revI
      (hm bs (by simp)) (hb bs (by simp))
    obtain ⟨t,ht,h2⟩:=ih ((keep mask bs).flatten.reverse++out)
      ((rowUnion (keep mask bs) (List.replicate N false)).reverse++revI)
      (fun b h=>hm b (by simp [h])) (fun b h=>hb b (by simp [h]))
    refine ⟨n+t,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul];omega
    · simpa [compactM,compactI,List.flatMap_cons,List.reverse_append,List.append_assoc,List.replicate_succ] using ticks_join h1 h2
end SharpSparseBases.Algorithm.Binary.TwoResidualMatrix
