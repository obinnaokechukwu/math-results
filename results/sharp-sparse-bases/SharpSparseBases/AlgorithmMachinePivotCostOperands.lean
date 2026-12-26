module
public import SharpSparseBases.AlgorithmMachineGridWordMulAddOwners
public import SharpSparseBases.AlgorithmMachinePivotBranch
public import SharpSparseBases.AlgorithmMachineCompactCopy
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotCostOperands
open Turing ConditionalTM2 StackLinker CountedStackCompiler
inductive Word | quota | minus | base | weight | count | zero | bCopy | mCopy | z1 | z2 | term | before | beforeCopy | after | scaled
deriving DecidableEq,Fintype,Repr
inductive CopyStage | base | minus | z1 | z2 | before deriving DecidableEq,Fintype,Repr
inductive MulStage | term | before | after | scaled deriving DecidableEq,Fintype,Repr
abbrev Bank:=Word⊕(Unit⊕GridWordMulAdd.Bank)
inductive Phase | copy (k:CopyStage) (q:CompactCopy.Phase) | reset (k:MulStage) | mul (k:MulStage) (q:GridWordMulAdd.Phase) | done
deriving DecidableEq,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Words:=Word→List Bool

def copySrc :CopyStage→Word
  | .base=>.base | .minus=>.minus | .before=>.before | _=>.zero
def copyDst:CopyStage→Word
  | .base=>.bCopy | .minus=>.mCopy | .z1=>.z1 | .z2=>.z2 | .before=>.beforeCopy
def copyNext:CopyStage→Phase
  | .base=>.copy .minus .take | .minus=>.copy .z1 .take | .z1=>.copy .z2 .take
  | .z2=>.reset .term | .before=>.reset .after
def copySlot (k:CopyStage):CompactCopy.Bank→Bank
  | .source=>.inl (copySrc k) | .out=>.inl (copyDst k) | .work=>.inr (.inl ())
def copyLayout (k:CopyStage):Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot k,by intro i j h;cases k <;> cases i <;> cases j <;> simp_all [copySlot,copySrc,copyDst]⟩,
    fun _=>Equiv.refl Bool⟩
def mulX:MulStage→Word
  | .term=>.count | .before=>.bCopy | .after=>.mCopy | .scaled=>.beforeCopy
def mulY:MulStage→Word
  | .term|.after=>.weight | _=>.quota
def mulA (_b:Bool):MulStage→Word
  | .term=>.z1 | .before=>.term | .after=>.before | .scaled=>.z2
def mulOut:MulStage→Word
  | .term=>.term | .before=>.before | .after=>.after | .scaled=>.scaled
def mulNext:MulStage→Phase
  | .term=>.reset .before | .before=>.copy .before .take | .after=>.reset .scaled | .scaled=>.done
def mulSlot (b:Bool) (k:MulStage):(j:GridWordMulAdd.Bank)→Bank
  | .inr _=>.inl (mulX k)
  | .inl (.mul .factor)=>.inl (mulY k)
  | .inl .running=>.inl (mulA b k)
  | .inl .result=>.inl (mulOut k)
  | j=>.inr (.inr j)
theorem mulSlot_injective (b:Bool) (k:MulStage):Function.Injective (mulSlot b k):=by
  cases b <;> cases k <;> decide

def mulLayout (b:Bool) (k:MulStage):Layout GridWordMulAdd.Alphabet Alphabet:=
  ⟨⟨mulSlot b k,mulSlot_injective b k⟩,fun _=>Equiv.refl Bool⟩

def machine (b:Bool):Phase→Stmt
  | .copy k q=>relocate (copyLayout k) (.copy k) (fun _=>copyNext k) (CompactCopy.machine q)
  | .reset k=>.load (fun _=>none) (.goto fun _=>.mul k (.rev .move))
  | .mul k q=>relocate (mulLayout b k) (.mul k) (fun _=>mulNext k) (GridWordMulAdd.machine q)
  | .done=>.halt
def owners (s:Words):Bank→List Bool
  | .inl k=>s k
  | .inr _=>[]
def cfg (q:Option Phase) (r:Reg) (s:Words):Cfg:=⟨q,r,owners s⟩
def afterCopy (k:CopyStage) (s:Words):Words:=Function.update s (copyDst k) (s (copySrc k))
def afterMul (b:Bool) (k:MulStage) (s:Words) (w x y a:ℕ):Words:=
  Function.update (Function.update (Function.update s (mulX k) []) (mulA b k) []) (mulOut k) (bits w (x*y+a))

theorem copy_run (b:Bool) (k:CopyStage) (s:Words) (r:Reg) (h:s (copyDst k)=[]):
    Ticks (TM2.step (machine b)) (2*(s (copySrc k)).length+3)
      (cfg (some (.copy k .take)) r s) (cfg (some (copyNext k)) none (afterCopy k s)):=by
  let xs:=s (copySrc k)
  have hc:=CompactCopy.encoded_copy xs [] r
  simp only [List.append_nil] at hc
  have hb:Related (copyLayout k) (.copy k) (fun _=>copyNext k)
      (CompactCopy.cfg .take r xs [] []) (cfg (some (.copy k .take)) r s):=by
    refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,xs,h]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (copyLayout k) (.copy k) (fun _=>copyNext k) CompactCopy.machine (machine b) (fun _=>rfl) hc hb
  have he:z=cfg (some (copyNext k)) none (afterCopy k s):=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (copyNext k) at hq
    change r=none at hr
    subst q;subst r;congr 1;funext j
    have H (j:CompactCopy.Bank):st (copySlot k j)=CompactCopy.owners xs [] xs j:=by
      have hh:=congrFun hproj j
      simp [project,copyLayout] at hh;exact hh
    cases j with
    | inr j=>cases j with
      | inl j=>cases j;exact H .work
      | inr j=>exact hf _ (by intro c;cases c <;> simp [copyLayout,copySlot])
    | inl j=>
      by_cases he:j=copyDst k
      · subst j;simpa [afterCopy,copySlot,CompactCopy.owners,owners,xs] using H .out
      · by_cases hs:j=copySrc k
        · subst j;have hh:=H .source
          simpa [afterCopy,copySlot,CompactCopy.owners,owners,Function.update_of_ne he,xs] using hh
        · have hh:=hf (.inl j) (by intro c;cases c <;> simp [copyLayout,copySlot,he,hs])
          simpa [cfg,owners,afterCopy,Function.update_of_ne he] using hh
  exact he ▸ hz

theorem mul_projection_frame (b:Bool) (k:MulStage) (s:Words) (w x y a:ℕ)
    (sy:s (mulY k)=bits w y) (j:GridWordMulAdd.Bank):
    owners (afterMul b k s w x y a) (mulSlot b k j)=GridWordMulAdd.postOwners w x y a j:=by
  have hxa:mulX k≠mulA b k:=by cases b <;> cases k <;> decide
  have hxo:mulX k≠mulOut k:=by cases k <;> decide
  have hya:mulY k≠mulA b k:=by cases b <;> cases k <;> decide
  have hyo:mulY k≠mulOut k:=by cases k <;> decide
  have hyx:mulY k≠mulX k:=by cases k <;> decide
  have hao:mulA b k≠mulOut k:=by cases b <;> cases k <;> decide
  cases j with
  | inr j=>cases j;simp [mulSlot,owners,afterMul,GridWordMulAdd.postOwners,hxa,hxo]
  | inl j=>
    cases j with
    | mul j=>cases j <;> simp [mulSlot,owners,afterMul,GridWordMulAdd.postOwners,hya,hyo,hyx,sy]
    | running=>simp [mulSlot,owners,afterMul,GridWordMulAdd.postOwners,hao]
    | result=>simp [mulSlot,owners,afterMul,GridWordMulAdd.postOwners]
    | work=>rfl
    | addPacket=>rfl
    | addScratch=>rfl

theorem mulOutside_frame (b:Bool) (k:MulStage) (s:Words) (w x y a:ℕ) (j:Bank)
    (h:∀c:GridWordMulAdd.Bank,j≠mulSlot b k c):
    owners (afterMul b k s w x y a) j=owners s j:=by
  cases j with
  | inr j=>rfl
  | inl j=>
    have hx:j≠mulX k:=fun he=>h (.inr ()) (congrArg Sum.inl he)
    have ha:j≠mulA b k:=fun he=>h (.inl .running) (congrArg Sum.inl he)
    have ho:j≠mulOut k:=fun he=>h (.inl .result) (congrArg Sum.inl he)
    simp [owners,afterMul,Function.update_of_ne hx,Function.update_of_ne ha,Function.update_of_ne ho]

theorem mul_run (b:Bool) (k:MulStage) (s:Words) (r:Reg) (w x y a:ℕ)
    (sx:s (mulX k)=bits w x) (sy:s (mulY k)=bits w y) (sa:s (mulA b k)=bits w a) (so:s (mulOut k)=[])
    (hx:x<2^w) (hy:y<2^w) (hh:x*y+a<2^w):
    ∃ t≤20*w^2+27*w+15, ∃ v,
      Ticks (TM2.step (machine b)) t (cfg (some (.reset k)) r s)
        (cfg (some (mulNext k)) v (afterMul b k s w x y a)):=by
  have hreset:TM2.step (machine b) (cfg (some (.reset k)) r s)=some (cfg (some (.mul k (.rev .move))) none s):=rfl
  obtain ⟨t,ht,v,hc⟩:=GridWordMulAdd.encoded w x y a hx hy hh
  have hb:Related (mulLayout b k) (.mul k) (fun _=>mulNext k)
      (GridWordMulAdd.input w x y a) (cfg (some (.mul k (.rev .move))) none s):=by
    refine ⟨rfl,rfl,?_⟩
    funext j
    rw [GridWordMulAdd.input_owners]
    cases j with
    | inr j=>cases j;simp [project,mulLayout,mulSlot,cfg,owners,GridWordMulAdd.preOwners,sx]
    | inl j=>cases j with
      | mul j=>cases j <;> simp [project,mulLayout,mulSlot,cfg,owners,GridWordMulAdd.preOwners,sy]
      | running=>simp [project,mulLayout,mulSlot,cfg,owners,GridWordMulAdd.preOwners,sa]
      | result=>simp [project,mulLayout,mulSlot,cfg,owners,GridWordMulAdd.preOwners,so]
      | work=>rfl
      | addPacket=>rfl
      | addScratch=>rfl
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (mulLayout b k) (.mul k) (fun _=>mulNext k) GridWordMulAdd.machine (machine b) (fun _=>rfl) hc hb
  have he:z=cfg (some (mulNext k)) v (afterMul b k s w x y a):=by
    rcases z with ⟨q,r',st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (mulNext k) at hq
    change r'=v at hr
    subst q;subst r';congr 1;funext j
    have H (j:GridWordMulAdd.Bank):st (mulSlot b k j)=GridWordMulAdd.postOwners w x y a j:=by
      have hh:=congrFun hproj j
      rw [GridWordMulAdd.output_owners] at hh
      simp [project,mulLayout] at hh;exact hh
    classical
    by_cases hm:∃c:GridWordMulAdd.Bank,mulSlot b k c=j
    · obtain ⟨c,rfl⟩:=hm
      exact (H c).trans (mul_projection_frame b k s w x y a sy c).symm
    · have ho (c:GridWordMulAdd.Bank):j≠mulSlot b k c:=fun he=>hm ⟨c,he.symm⟩
      exact (hf j ho).trans (mulOutside_frame b k s w x y a j ho).symm
  exact ⟨1+t,by omega,v,ticks_join (ticks_one hreset) (he ▸ hz)⟩

def inputWords (w s B W n:ℕ):Words
  | .quota=>bits w s | .minus=>bits w (s-1) | .base=>bits w B
  | .weight=>bits w W | .count=>bits w n | .zero=>bits w 0 | _=>[]
def outputWords (w s B W n:ℕ):Words
  | .quota=>bits w s | .minus=>bits w (s-1) | .base=>bits w B
  | .weight=>bits w W | .zero=>bits w 0
  | .after=>bits w ((s-1)*W+(B*s+n*W))
  | .scaled=>bits w ((B*s+n*W)*s) | _=>[]
theorem encoded_cost (w s B W n:ℕ) (r:Reg)
    (hs:s<2^w) (hB:B<2^w) (hW:W<2^w) (hn:n<2^w)
    (ht:n*W<2^w) (hb:B*s+n*W<2^w)
    (ha:(s-1)*W+(B*s+n*W)<2^w) (hc:(B*s+n*W)*s<2^w):
    ∃ t≤80*w^2+118*w+76,∃ v,
      Ticks (TM2.step (machine false)) t
        (cfg (some (.copy .base .take)) r (inputWords w s B W n))
        (cfg none v (outputWords w s B W n)):=by
  let W0:=inputWords w s B W n
  let W1:=afterCopy .base W0
  let W2:=afterCopy .minus W1
  let W3:=afterCopy .z1 W2
  let W4:=afterCopy .z2 W3
  let W5:=afterMul false .term W4 w n W 0
  let W6:=afterMul false .before W5 w B s (n*W)
  let W7:=afterCopy .before W6
  let W8:=afterMul false .after W7 w (s-1) W (B*s+n*W)
  let W9:=afterMul false .scaled W8 w (B*s+n*W) s 0
  have h₁:Ticks (TM2.step (machine false)) (2*w+3) (cfg (some (.copy .base .take)) r W0)
      (cfg (some (.copy .minus .take)) none W1):=by
    simpa [W0,W1,copySrc,copyNext,inputWords,bits_length] using copy_run false .base W0 r (by rfl)
  have h₂:Ticks (TM2.step (machine false)) (2*w+3) (cfg (some (.copy .minus .take)) none W1)
      (cfg (some (.copy .z1 .take)) none W2):=by
    simpa [W0,W1,W2,afterCopy,copySrc,copyDst,copyNext,inputWords,bits_length] using copy_run false .minus W1 none (by rfl)
  have h₃:Ticks (TM2.step (machine false)) (2*w+3) (cfg (some (.copy .z1 .take)) none W2)
      (cfg (some (.copy .z2 .take)) none W3):=by
    simpa [W0,W1,W2,W3,afterCopy,copySrc,copyDst,copyNext,inputWords,bits_length] using copy_run false .z1 W2 none (by rfl)
  have h₄:Ticks (TM2.step (machine false)) (2*w+3) (cfg (some (.copy .z2 .take)) none W3)
      (cfg (some (.reset .term)) none W4):=by
    simpa [W0,W1,W2,W3,W4,afterCopy,copySrc,copyDst,copyNext,inputWords,bits_length] using copy_run false .z2 W3 none (by rfl)
  obtain ⟨t5,ht5,v5,h₅⟩:=mul_run false .term W4 none w n W 0 (by rfl) (by rfl) (by rfl) (by rfl) hn hW (by simpa using ht)
  obtain ⟨t6,ht6,v6,h₆⟩:=mul_run false .before W5 v5 w B s (n*W) (by rfl) (by rfl) (by simp [W5,afterMul,mulOut,mulA]) (by rfl) hB hs hb
  have h₇:Ticks (TM2.step (machine false)) (2*w+3) (cfg (some (.copy .before .take)) v6 W6)
      (cfg (some (.reset .after)) none W7):=by
    simpa [W6,W7,afterMul,copySrc,copyNext,mulOut,bits_length] using copy_run false .before W6 v6 (by rfl)
  obtain ⟨t8,ht8,v8,h₈⟩:=mul_run false .after W7 none w (s-1) W (B*s+n*W)
    (by rfl) (by rfl) (by simp [W7,W6,afterCopy,copyDst,afterMul,mulA,mulOut]) (by rfl) (by omega) hW ha
  obtain ⟨t9,ht9,v9,h₉⟩:=mul_run false .scaled W8 v8 w (B*s+n*W) s 0
    (by simp [W8,W7,W6,afterMul,afterCopy,mulX,mulA,mulOut,copyDst,copySrc])
    (by rfl) (by rfl) (by rfl) hb hs (by simpa using hc)
  have he:W9=outputWords w s B W n:=by
    funext j;cases j <;> simp [W9,W8,W7,W6,W5,W4,W3,W2,W1,W0,afterMul,afterCopy,mulA,mulX,mulOut,copySrc,copyDst,inputWords,outputWords]
  have hlast:TM2.step (machine false) (cfg (some .done) v9 W9)=some (cfg none v9 (outputWords w s B W n)):=by rw [he];rfl
  have hrun:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈) h₉) (ticks_one hlast)
  exact ⟨_,by omega,v9,hrun⟩
theorem stack_calls (b:Bool) (p:Phase):stackCalls (machine b p)≤3:=by
  cases p with
  | copy k p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | mul k p=>
    rw [machine,relocate_calls]
    cases p with
    | rev p=>rw [GridWordMulAdd.machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
    | calcWord p=>rw [GridWordMulAdd.machine,relocate_calls];exact MulAdd.stack_calls p
    | done=>decide
  | reset k=>simp [machine,stackCalls]
  | done=>simp [machine,stackCalls]
theorem cost_after_exact (s B W n:ℕ) (hs:0<s):
    (s-1)*W+(B*s+(n+1)*W)=PivotInteger.costNum s (B+W) W n:=by
  unfold PivotInteger.costNum
  have h:(s-1)*W+W=s*W:=by
    calc
      (s-1)*W+W=((s-1)+1)*W:=by ring
      _=s*W:=by rw [Nat.sub_add_cancel (show 1≤s by omega)]
  calc
    (s-1)*W+(B*s+(n+1)*W)=B*s+n*W+((s-1)*W+W):=by ring
    _=s*(B+W)+n*W:=by rw [h];ring
theorem scaled_before_exact (s B W n:ℕ):
    (B*s+(n+1)*W)*s=s*PivotInteger.costNum s B W (n+1):=by
  unfold PivotInteger.costNum;ring
theorem encoded_source_cost (w s B W n:ℕ) (r:Reg) (hs:0<s)
    (hs':s<2^w) (hB:B<2^w) (hW:W<2^w) (hn:n+1<2^w)
    (ha:PivotInteger.costNum s (B+W) W n<2^w)
    (hc:s*PivotInteger.costNum s B W (n+1)<2^w):
    ∃ t≤80*w^2+118*w+76,∃ v z,
      Ticks (TM2.step (machine false)) t
        (cfg (some (.copy .base .take)) r (inputWords w s B W (n+1))) z ∧
      z.l=none ∧ z.var=v ∧
      z.stk (.inl .after)=bits w (PivotInteger.costNum s (B+W) W n) ∧
      z.stk (.inl .scaled)=bits w (s*PivotInteger.costNum s B W (n+1)) ∧
      z.stk (.inl .base)=bits w B:=by
  have hb:B*s+(n+1)*W<2^w:=by
    have hh: B*s+(n+1)*W≤s*(B*s+(n+1)*W):=by
      conv_lhs=>rw [←one_mul (B*s+(n+1)*W)]
      exact Nat.mul_le_mul_right _ (by omega)
    apply lt_of_le_of_lt hh
    simpa [PivotInteger.costNum,Nat.mul_comm B s] using hc
  have ht:(n+1)*W<2^w:=by omega
  obtain ⟨t,ht',v,hr⟩:=encoded_cost w s B W (n+1) r hs' hB hW hn ht hb
    (by rw [cost_after_exact s B W n hs];exact ha)
    (by rw [scaled_before_exact];exact hc)
  refine ⟨t,ht',v,_,hr,rfl,rfl,?_,?_,rfl⟩
  · change bits w ((s-1)*W+(B*s+(n+1)*W))=_
    rw [cost_after_exact s B W n hs]
  · change bits w ((B*s+(n+1)*W)*s)=_
    rw [scaled_before_exact]
end SharpSparseBases.Algorithm.Binary.PivotCostOperands
