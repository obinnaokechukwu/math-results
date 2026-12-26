module
public import SharpSparseBases.AlgorithmMachineTwoLibraryOps

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoLibraryOps
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
set_option linter.unusedSimpArgs false
theorem source_ne_dest (p:Route):source p≠dest p:=fun h=>p.property (Bank.data.inj h)
theorem copy_run (p:Route) (s:Bank→List Bool) (hw:s (.work 0)=[]):
    Ticks (TM2.step (machine (.copy p))) (2*(s (source p)).length+4)
      (cfg (some (.copy .take)) s) (cfg none (Function.update s (dest p) (s (source p)++s (dest p)))):=by
  let x:=s (source p)
  let y:=s (dest p)
  have h:=CompactCopy.encoded_copy x y none
  apply transfer (.copy p) (copyLayout p) Phase.copy CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j
    cases j <;> simp [project,copyLayout,copySlot,cfg,CompactCopy.cfg,CompactCopy.owners,x,y,hw]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,CompactCopy.owners,Function.update_of_ne,source_ne_dest,x,y,hw] ; simp [dest,hw]
  · intro j hj
    exact Function.update_of_ne (hj .out) _ _
def bitsWord (m:TwoTemplateBits.Mode) (n:ℕ):List Bool:=
  match m with
  | .zeros=>List.replicate n false | .ones=>List.replicate n true
  | .unit=>true::List.replicate (n-1) false
  | .unitRev=>List.replicate (n-1) false++[true]

theorem bits_child (m:TwoTemplateBits.Mode) (xs out:List Bool)
    (hm:m=.unit ∨ m=.unitRev→xs≠[]):
    ∃ q≤2*xs.length+5,Ticks (TM2.step (TwoTemplateBits.machine m)) q
      (TwoTemplateBits.cfg (some .init) none xs [] out)
      (TwoTemplateBits.cfg none none xs [] (bitsWord m xs.length++out)):=by
  cases m with
  | zeros=>exact ⟨_,le_rfl,TwoTemplateBits.repeat_run .zeros (Or.inl rfl) xs out none⟩
  | ones=>exact ⟨_,le_rfl,TwoTemplateBits.repeat_run .ones (Or.inr rfl) xs out none⟩
  | unit=>
    cases xs with
    | nil=>exact (hm (Or.inl rfl) rfl).elim
    | cons x xs=>
      refine ⟨2*xs.length+6,by simp,?_⟩
      simpa [bitsWord,List.length_cons] using TwoTemplateBits.unit_run .unit (Or.inl rfl) x xs out none
  | unitRev=>
    cases xs with
    | nil=>exact (hm (Or.inr rfl) rfl).elim
    | cons x xs=>
      refine ⟨2*xs.length+6,by simp,?_⟩
      simpa [bitsWord,List.length_cons] using TwoTemplateBits.unit_run .unitRev (Or.inr rfl) x xs out none

theorem bits_run (p:Route) (m:TwoTemplateBits.Mode) (s:Bank→List Bool) (hw:s (.work 0)=[])
    (hm:m=.unit ∨ m=.unitRev→s (source p)≠[]):
    ∃ q≤2*(s (source p)).length+6,Ticks (TM2.step (machine (.bits p m))) q
      (cfg (some (.bits .init)) s) (cfg none (Function.update s (dest p) (bitsWord m (s (source p)).length++s (dest p)))):=by
  let x:=s (source p)
  let y:=s (dest p)
  obtain ⟨q,hq,h⟩:=bits_child m x y hm
  change q≤2*(s (source p)).length+5 at hq
  refine ⟨q+1,by omega,?_⟩
  apply transfer (.bits p m) (bitsLayout p) Phase.bits (TwoTemplateBits.machine m) (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j
    cases j <;> simp [project,bitsLayout,bitsSlot,cfg,TwoTemplateBits.cfg,TwoTemplateBits.owners,x,y,hw]
  · funext j;cases j <;> simp [project,bitsLayout,bitsSlot,TwoTemplateBits.owners,Function.update_of_ne,source_ne_dest,x,y,hw] ; simp [dest,hw]
  · intro j hj
    exact Function.update_of_ne (hj .out) _ _
theorem bits_zero (n:ℕ):bitsWord .zeros n=bits n 0:=OnesWire.bits_zero_word n |>.symm
theorem bits_unit (n:ℕ) (hn:0<n):bitsWord .unit n=bits n 1:=by
  cases n with
  | zero=>omega
  | succ n=>simp [bitsWord,bits,OnesWire.bits_zero_word]
theorem bits_unit_rev (n:ℕ) (hn:0<n):bitsWord .unitRev n=(bits n 1).reverse:=by
  cases n with
  | zero=>omega
  | succ n=>exact (OnesWire.bits_one_word n).symm
end SharpSparseBases.Algorithm.Binary.TwoLibraryOps
