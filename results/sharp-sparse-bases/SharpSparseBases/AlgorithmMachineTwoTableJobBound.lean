module
public import SharpSparseBases.AlgorithmMachineTwoTableJob
public import SharpSparseBases.AlgorithmMachineTwoSourceJobBound

/-! Actual original-table job clock, including retained-prefix copy,
one/two restoring physical row reads and actual factorial job packet
production. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTableJob
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
variable {N R r p:ℕ} {Z:Fin 0→Type}
def tableJobBound (w l:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (xs:List (TwoPlanList.Kind×ℕ)) (fields:Fin 12→List Bool):ℕ :=
  2*(prefixWire pre).length+3+2*(3*(TwoTableRead.tableWire (TwoTableRead.sourceRows T)).length+5)+
    TwoSourceJob.sourceJobBound N r p w l xs fields+1

theorem first_job_bounded (a:Bool) (w l B:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (x:Fin R) (c:Fin r) (fields:Fin 12→List Bool) (out:List Bool) (hw:B*B+2*B<w)
    (hf:∀ j,occurrenceCount pre j+l≤B):
    ∃ t≤tableJobBound w l T pre (TwoFactorRowsBounds.firstInputs (occurrenceCount pre) (columnKindOfRow (row T x) c)) fields,Ticks (TM2.step (machine false a)) t (source false w l T pre x x c fields out)
      (target false a w l T pre (TwoFactorRowsBounds.firstInputs (occurrenceCount pre) (columnKindOfRow (row T x) c)) fields out):=by
  let j:=TwoSourceJob.input false w l pre (row T x) (row T x) c fields out
  let rs:=TwoTableRead.sourceRows T
  let table:=TwoTableRead.tableWire rs
  let i:=rawIndex x.val
  let pw:=prefixWire pre
  let j0:=rawJob j.stk
  let j1:=Function.update j0 jobPrefix pw
  have h₁:=copy_run false a j0 table pw i [] (raw_prefix j.stk)
  obtain ⟨t,htb,ht⟩:=TwoTableRead.encoded_source_bounded T x
  have h0:j1 (jobRow false)=[]:=by
    rw [show j1=Function.update j0 jobPrefix pw from rfl,Function.update_of_ne (by decide)]
    exact raw_row j.stk _
  have h₂:=read_run false a false j1 pw rs x.val (rowWire T x) [] t h0 ht
  have he:Function.update j1 (jobRow false) (rowWire T x)=j.stk:=by
    funext q
    have hp:j.stk jobPrefix=pw:=rfl
    have hX:j.stk (jobRow false)=rowWire T x:=rfl
    have hY:j.stk (jobRow true)=[]:=rfl
    unfold j1 j0 rawJob emptyRows
    by_cases h:q=jobPrefix
    · subst q;simp [Function.update,jobPrefix,jobRow];exact hp.symm
    · by_cases h':q=jobRow false
      · subst q;simp [Function.update,jobRow];exact hX.symm
      · by_cases h'':q=jobRow true
        · subst q;simp [Function.update,jobRow];exact hY.symm
        · simp [Function.update_of_ne,h,h',h'']
  rw [he] at h₂
  obtain ⟨n,hnb,hj⟩:=TwoSourceJob.first_job_bounded a w l B pre (row T x) c fields out hw hf
  have h₃:=job_run false a j _ table pw n rfl rfl rfl rfl hj
  refine ⟨_,?_,ticks_join (ticks_join h₁ h₂) h₃⟩
  unfold tableJobBound
  dsimp [pw]
  omega

theorem pair_job_bounded (a:Bool) (w l B:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (x y:Fin R) (c:Fin r) (fields:Fin 12→List Bool) (out:List Bool) (hw:B*B+2*B<w)
    (hf:∀ j,occurrenceCount pre j+l≤B):
    ∃ t≤tableJobBound w l T pre (TwoFactorRowsBounds.pairInputs (occurrenceCount pre) (columnKindOfRow (row T x) c) (columnKindOfRow (row T y) c)) fields,Ticks (TM2.step (machine true a)) t (source true w l T pre x y c fields out)
      (target true a w l T pre (TwoFactorRowsBounds.pairInputs (occurrenceCount pre) (columnKindOfRow (row T x) c) (columnKindOfRow (row T y) c)) fields out):=by
  let j:=TwoSourceJob.input true w l pre (row T x) (row T y) c fields out
  let rs:=TwoTableRead.sourceRows T
  let table:=TwoTableRead.tableWire rs
  let ix:=rawIndex x.val
  let iy:=rawIndex y.val
  let pw:=prefixWire pre
  let j0:=rawJob j.stk
  let j1:=Function.update j0 jobPrefix pw
  let j2:=Function.update j1 (jobRow false) (rowWire T x)
  have h₁:=copy_run true a j0 table pw ix iy (raw_prefix j.stk)
  obtain ⟨tx,htxb,htx⟩:=TwoTableRead.encoded_source_bounded T x
  have h0:j1 (jobRow false)=[]:=by
    rw [show j1=Function.update j0 jobPrefix pw from rfl,Function.update_of_ne (by decide)]
    exact raw_row j.stk _
  have h₂:=read_run true a false j1 pw rs x.val (rowWire T x) iy tx h0 htx
  obtain ⟨ty,htyb,hty⟩:=TwoTableRead.encoded_source_bounded T y
  have h0':j2 (jobRow true)=[]:=by
    rw [show j2=Function.update j1 (jobRow false) (rowWire T x) from rfl,Function.update_of_ne (by decide),
      show j1=Function.update j0 jobPrefix pw from rfl,Function.update_of_ne (by decide)]
    exact raw_row j.stk _
  have h₃:=read_run true a true j2 pw rs y.val (rowWire T y) [] ty h0' hty
  have he:Function.update j2 (jobRow true) (rowWire T y)=j.stk:=by
    funext q
    have hp:j.stk jobPrefix=pw:=rfl
    have hX:j.stk (jobRow false)=rowWire T x:=rfl
    have hY:j.stk (jobRow true)=rowWire T y:=rfl
    unfold j2 j1 j0 rawJob emptyRows
    by_cases h:q=jobPrefix
    · subst q;simp [Function.update,jobPrefix,jobRow];exact hp.symm
    · by_cases h':q=jobRow false
      · subst q;simp [Function.update,jobRow];exact hX.symm
      · by_cases h'':q=jobRow true
        · subst q;simp [Function.update,jobRow];exact hY.symm
        · simp [Function.update_of_ne,h,h',h'']
  rw [he] at h₃
  obtain ⟨n,hnb,hj⟩:=TwoSourceJob.pair_job_bounded a w l B pre (row T x) (row T y) c fields out hw hf
  have h₄:=job_run true a j _ table pw n rfl rfl rfl rfl hj
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄⟩
  unfold tableJobBound
  dsimp [pw]
  omega
end SharpSparseBases.Algorithm.Binary.TwoTableJob
