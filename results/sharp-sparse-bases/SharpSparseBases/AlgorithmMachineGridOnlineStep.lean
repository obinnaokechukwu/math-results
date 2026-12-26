module
public import SharpSparseBases.AlgorithmMachineGridWordMulAddOwners
public import SharpSparseBases.AlgorithmMachineGridScoreOnlineBounds
public import SharpSparseBases.AlgorithmMachineCompactCopy
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridOnlineStep
open Turing ConditionalTM2 StackLinker
inductive Word | oldD | oldP | oldN | num | den | zero | dCopy | zM | zD | zOther | term | newD | newP | newN
deriving DecidableEq,Fintype,Repr
inductive CopyStage | dCopy | zM | zD | zOther deriving DecidableEq,Fintype,Repr
inductive MulStage | term | den | pos | neg deriving DecidableEq,Fintype,Repr
abbrev Bank:=Word⊕(Unit⊕GridWordMulAdd.Bank)
inductive Phase | copy (k:CopyStage) (q:CompactCopy.Phase) | reset (k:MulStage) | mul (k:MulStage) (q:GridWordMulAdd.Phase) | done
deriving DecidableEq,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Words:=Word→List Bool

def copySrc :CopyStage→Word
  | .dCopy=>.oldD | _=>.zero
def copyDst:CopyStage→Word
  | .dCopy=>.dCopy | .zM=>.zM | .zD=>.zD | .zOther=>.zOther
def copyNext:CopyStage→Phase
  | .dCopy=>.copy .zM .take | .zM=>.copy .zD .take | .zD=>.copy .zOther .take | .zOther=>.reset .term
def copySlot (k:CopyStage):CompactCopy.Bank→Bank
  | .source=>.inl (copySrc k) | .out=>.inl (copyDst k) | .work=>.inr (.inl ())
def copyLayout (k:CopyStage):Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot k,by intro i j h;cases k <;> cases i <;> cases j <;> simp_all [copySlot,copySrc,copyDst]⟩,
    fun _=>Equiv.refl Bool⟩

def mulX:MulStage→Word
  | .term=>.dCopy | .den=>.oldD | .pos=>.oldP | .neg=>.oldN
def mulY:MulStage→Word
  | .term=>.num | _=>.den
def mulA (b:Bool):MulStage→Word
  | .term=>.zM | .den=>.zD | .pos=>if b then .term else .zOther
  | .neg=>if b then .zOther else .term
def mulOut:MulStage→Word
  | .term=>.term | .den=>.newD | .pos=>.newP | .neg=>.newN
def mulNext:MulStage→Phase
  | .term=>.reset .den | .den=>.reset .pos | .pos=>.reset .neg | .neg=>.done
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

open GridOnline

def inputWords (w:ℕ) (s:State) (q:Atom):Words
  | .oldD=>bits w s.den | .oldP=>bits w s.pos | .oldN=>bits w s.neg
  | .num=>bits w q.num | .den=>bits w q.den | .zero=>bits w 0
  | _=>[]
def outputWords (w:ℕ) (s:State) (q:Atom):Words
  | .newD=>bits w (step s q).den | .newP=>bits w (step s q).pos | .newN=>bits w (step s q).neg
  | .num=>bits w q.num | .den=>bits w q.den | .zero=>bits w 0
  | _=>[]

theorem encoded_step (w:ℕ) (s:State) (q:Atom) (r:Reg)
    (hD:s.den<2^w) (hP:s.pos<2^w) (hN:s.neg<2^w)
    (hn:q.num<2^w) (hd:q.den<2^w) (hterm:s.den*q.num<2^w)
    (hD':(step s q).den<2^w) (hP':(step s q).pos<2^w) (hN':(step s q).neg<2^w):
    ∃ t≤80*w^2+116*w+73,∃ v,
      Ticks (TM2.step (machine q.positive)) t
        (cfg (some (.copy .dCopy .take)) r (inputWords w s q))
        (cfg none v (outputWords w s q)):=by
  let b:=q.positive
  let W0:=inputWords w s q
  let W1:=afterCopy .dCopy W0
  let W2:=afterCopy .zM W1
  let W3:=afterCopy .zD W2
  let W4:=afterCopy .zOther W3
  have h₁:Ticks (TM2.step (machine b)) (2*w+3) (cfg (some (.copy .dCopy .take)) r W0)
      (cfg (some (.copy .zM .take)) none W1):=by
    simpa [W0,W1,copySrc,copyNext,inputWords,bits_length] using copy_run b .dCopy W0 r (by rfl)
  have h₂:Ticks (TM2.step (machine b)) (2*w+3) (cfg (some (.copy .zM .take)) none W1)
      (cfg (some (.copy .zD .take)) none W2):=by
    simpa [W0,W1,W2,afterCopy,copySrc,copyDst,copyNext,inputWords,bits_length] using copy_run b .zM W1 none (by rfl)
  have h₃:Ticks (TM2.step (machine b)) (2*w+3) (cfg (some (.copy .zD .take)) none W2)
      (cfg (some (.copy .zOther .take)) none W3):=by
    simpa [W0,W1,W2,W3,afterCopy,copySrc,copyDst,copyNext,inputWords,bits_length] using copy_run b .zD W2 none (by rfl)
  have h₄:Ticks (TM2.step (machine b)) (2*w+3) (cfg (some (.copy .zOther .take)) none W3)
      (cfg (some (.reset .term)) none W4):=by
    simpa [W0,W1,W2,W3,W4,afterCopy,copySrc,copyDst,copyNext,inputWords,bits_length] using copy_run b .zOther W3 none (by rfl)
  let M:=s.den*q.num
  let Apos:=if b then M else 0
  let Aneg:=if b then 0 else M
  let W5:=afterMul b .term W4 w s.den q.num 0
  let W6:=afterMul b .den W5 w s.den q.den 0
  let W7:=afterMul b .pos W6 w s.pos q.den Apos
  let W8:=afterMul b .neg W7 w s.neg q.den Aneg
  have hm:M+0<2^w:=by simpa [M] using hterm
  obtain ⟨t5,ht5,v5,h₅⟩:=mul_run b .term W4 none w s.den q.num 0 (by rfl) (by rfl) (by rfl) (by rfl) hD hn hm
  obtain ⟨t6,ht6,v6,h₆⟩:=mul_run b .den W5 v5 w s.den q.den 0 (by rfl) (by rfl) (by rfl) (by rfl) hD hd (by simpa [step] using hD')
  have hpos:s.pos*q.den+Apos<2^w:=hP'
  have hneg:s.neg*q.den+Aneg<2^w:=hN'
  have haP:W6 (mulA b .pos)=bits w Apos:=by
    cases h:q.positive <;> simp [b,h,W6,W5,W4,W3,W2,W1,W0,afterMul,afterCopy,mulA,mulX,mulOut,copySrc,copyDst,inputWords,Apos,M]
  obtain ⟨t7,ht7,v7,h₇⟩:=mul_run b .pos W6 v6 w s.pos q.den Apos (by rfl) (by rfl) haP (by rfl) hP hd hpos
  have haN:W7 (mulA b .neg)=bits w Aneg:=by
    cases h:q.positive <;> simp [b,h,W7,W6,W5,W4,W3,W2,W1,W0,afterMul,afterCopy,mulA,mulX,mulOut,copySrc,copyDst,inputWords,Apos,Aneg,M]
  have hxN:W7 (mulX .neg)=bits w s.neg:=by
    cases h:q.positive <;> simp [b,h,W7,W6,W5,W4,W3,W2,W1,W0,afterMul,afterCopy,mulA,mulX,mulOut,copySrc,copyDst,inputWords,Apos,M]
  have hyN:W7 (mulY .neg)=bits w q.den:=by
    cases h:q.positive <;> simp [b,h,W7,W6,W5,W4,W3,W2,W1,W0,afterMul,afterCopy,mulA,mulX,mulY,mulOut,copySrc,copyDst,inputWords,Apos,M]
  have hoN:W7 (mulOut .neg)=[]:=by
    cases h:q.positive <;> simp [b,h,W7,W6,W5,W4,W3,W2,W1,W0,afterMul,afterCopy,mulA,mulX,mulOut,copySrc,copyDst,inputWords,Apos,M]
  obtain ⟨t8,ht8,v8,h₈⟩:=mul_run b .neg W7 v7 w s.neg q.den Aneg hxN hyN haN hoN hN hd hneg
  have he:W8=outputWords w s q:=by
    funext j
    cases h:q.positive <;> cases j <;>
      simp [b,h,W8,W7,W6,W5,W4,W3,W2,W1,W0,afterMul,afterCopy,mulA,mulX,mulOut,copySrc,copyDst,inputWords,outputWords,Apos,Aneg,M,step]
  have h₉:TM2.step (machine b) (cfg (some .done) v8 W8)=some (cfg none v8 (outputWords w s q)):=by rw [he];rfl
  have hrun:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈) (ticks_one h₉)
  exact ⟨_,by omega,v8,hrun⟩

end SharpSparseBases.Algorithm.Binary.GridOnlineStep
