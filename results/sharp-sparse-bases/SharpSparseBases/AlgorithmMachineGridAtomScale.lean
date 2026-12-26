module
public import SharpSparseBases.AlgorithmMachineGridWordMulAddOwners
public import SharpSparseBases.AlgorithmMachineCompactCopy
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridAtomScale
open Turing ConditionalTM2 StackLinker

inductive Word | num | den | RT | B | zero | one | scratch | numOut | denOut
deriving DecidableEq,Fintype,Repr
inductive Mode | unit | cross | vanish deriving DecidableEq,Fintype,Repr
abbrev Bank:=Word⊕(Unit⊕GridWordMulAdd.Bank)
inductive Phase | copy (side:Bool) (q:CompactCopy.Phase) | reset (side:Bool)
  | mul (side:Bool) (q:GridWordMulAdd.Phase) | done
deriving DecidableEq,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Words:=Word→List Bool

def factor (m:Mode) (side:Bool):Word:=
  match m,side with
  | .unit,_=>.one
  | .cross,false=>.RT | .cross,true=>.B
  | .vanish,false=>.zero | .vanish,true=>.one
def arg (side:Bool):Word:=if side then .den else .num
def result (side:Bool):Word:=if side then .denOut else .numOut
def next (side:Bool):Phase:=if side then .done else .copy true .take
def copySlot:CompactCopy.Bank→Bank
  | .source=>.inl .zero | .out=>.inl .scratch | .work=>.inr (.inl ())
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro i j h;cases i <;> cases j <;> simp_all [copySlot]⟩,fun _=>Equiv.refl Bool⟩
def mulSlot (m:Mode) (side:Bool):GridWordMulAdd.Bank→Bank
  | .inr _=>.inl (arg side)
  | .inl (.mul .factor)=>.inl (factor m side)
  | .inl .running=>.inl .scratch
  | .inl .result=>.inl (result side)
  | j=>.inr (.inr j)
def mulLayout (m:Mode) (side:Bool):Layout GridWordMulAdd.Alphabet Alphabet:=
  ⟨⟨mulSlot m side,by cases m <;> cases side <;> decide⟩,fun _=>Equiv.refl Bool⟩
def machine (m:Mode):Phase→Stmt
  | .copy b q=>relocate copyLayout (.copy b) (fun _=>.reset b) (CompactCopy.machine q)
  | .reset b=>.load (fun _=>none) (.goto fun _=>.mul b (.rev .move))
  | .mul b q=>relocate (mulLayout m b) (.mul b) (fun _=>next b) (GridWordMulAdd.machine q)
  | .done=>.halt

def owners (s:Words):Bank→List Bool
  | .inl k=>s k
  | .inr _=>[]
def cfg (q:Option Phase) (r:Reg) (s:Words):Cfg:=⟨q,r,owners s⟩
def afterCopy (s:Words):Words:=Function.update s .scratch (s .zero)
def afterMul (side:Bool) (s:Words) (w x y:ℕ):Words:=
  Function.update (Function.update (Function.update s (arg side) []) .scratch []) (result side) (bits w (x*y))

theorem copy_run (m:Mode) (side:Bool) (s:Words) (r:Reg) (h:s .scratch=[]):
    Ticks (TM2.step (machine m)) (2*(s .zero).length+3)
      (cfg (some (.copy side .take)) r s) (cfg (some (.reset side)) none (afterCopy s)):=by
  let xs:=s .zero
  have hc:=CompactCopy.encoded_copy xs [] r
  simp only [List.append_nil] at hc
  have hb:Related copyLayout (.copy side) (fun _=>.reset side) (CompactCopy.cfg .take r xs [] [])
      (cfg (some (.copy side .take)) r s):=by
    refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,xs,h]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run copyLayout (.copy side) (fun _=>.reset side)
    CompactCopy.machine (machine m) (fun _=>rfl) hc hb
  have he:z=cfg (some (.reset side)) none (afterCopy s):=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hv,hp⟩:=hr
    change q=some (.reset side) at hq;change r=none at hv
    subst q;subst r;congr 1;funext k
    have H (j:CompactCopy.Bank):st (copySlot j)=CompactCopy.owners xs [] xs j:=by
      have hh:=congrFun hp j;simp [project,copyLayout] at hh;exact hh
    cases k with
    | inr k=>cases k with
      | inl k=>cases k;exact H .work
      | inr k=>exact hf _ (by intro i;cases i <;> simp [copyLayout,copySlot])
    | inl k=>
      cases k with
      | zero=>exact H .source
      | scratch=>exact H .out
      | num=>exact hf _ (by intro i;cases i <;> simp [copyLayout,copySlot])
      | den=>exact hf _ (by intro i;cases i <;> simp [copyLayout,copySlot])
      | RT=>exact hf _ (by intro i;cases i <;> simp [copyLayout,copySlot])
      | B=>exact hf _ (by intro i;cases i <;> simp [copyLayout,copySlot])
      | one=>exact hf _ (by intro i;cases i <;> simp [copyLayout,copySlot])
      | numOut=>exact hf _ (by intro i;cases i <;> simp [copyLayout,copySlot])
      | denOut=>exact hf _ (by intro i;cases i <;> simp [copyLayout,copySlot])
  exact he ▸ hz

theorem mul_run (m:Mode) (b:Bool) (s:Words) (r:Reg) (w x y:ℕ)
    (sx:s (arg b)=bits w x) (sy:s (factor m b)=bits w y)
    (sz:s .scratch=bits w 0) (so:s (result b)=[])
    (hx:x<2^w) (hy:y<2^w) (hxy:x*y<2^w):
    ∃ t≤20*w^2+27*w+15,∃ v,
      Ticks (TM2.step (machine m)) t (cfg (some (.reset b)) r s)
        (cfg (some (next b)) v (afterMul b s w x y)):=by
  have hrst:TM2.step (machine m) (cfg (some (.reset b)) r s)=
      some (cfg (some (.mul b (.rev .move))) none s):=rfl
  obtain ⟨t,ht,v,hc⟩:=GridWordMulAdd.encoded w x y 0 hx hy (by simpa using hxy)
  have hb:Related (mulLayout m b) (.mul b) (fun _=>next b) (GridWordMulAdd.input w x y 0)
      (cfg (some (.mul b (.rev .move))) none s):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    rw [GridWordMulAdd.input_owners]
    cases j with
    | inr j=>cases j;simp [project,mulLayout,mulSlot,cfg,owners,GridWordMulAdd.preOwners,sx]
    | inl j=>cases j with
      | mul j=>cases j <;> simp [project,mulLayout,mulSlot,cfg,owners,GridWordMulAdd.preOwners,sy]
      | running=>simp [project,mulLayout,mulSlot,cfg,owners,GridWordMulAdd.preOwners,sz]
      | result=>simp [project,mulLayout,mulSlot,cfg,owners,GridWordMulAdd.preOwners,so]
      | work=>rfl
      | addPacket=>rfl
      | addScratch=>rfl
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (mulLayout m b) (.mul b) (fun _=>next b)
    GridWordMulAdd.machine (machine m) (fun _=>rfl) hc hb
  have he:z=cfg (some (next b)) v (afterMul b s w x y):=by
    rcases z with ⟨q,v',st⟩
    obtain ⟨hq,hv,hp⟩:=hr
    change q=some (next b) at hq;change v'=v at hv
    subst q;subst v';congr 1;funext k
    have H (j:GridWordMulAdd.Bank):st (mulSlot m b j)=GridWordMulAdd.postOwners w x y 0 j:=by
      have hh:=congrFun hp j;rw [GridWordMulAdd.output_owners] at hh
      simp [project,mulLayout] at hh;exact hh
    classical
    by_cases hk:∃j:GridWordMulAdd.Bank,mulSlot m b j=k
    · obtain ⟨j,rfl⟩:=hk
      rw [H]
      have hxa:arg b≠.scratch:=by cases b <;> decide
      have hxo:arg b≠result b:=by cases b <;> decide
      have hys:factor m b≠.scratch:=by cases m <;> cases b <;> decide
      have hyo:factor m b≠result b:=by cases m <;> cases b <;> decide
      have hyx:factor m b≠arg b:=by cases m <;> cases b <;> decide
      have hso:Word.scratch≠result b:=by cases b <;> decide
      cases j with
      | inr j=>cases j;simp [mulSlot,owners,afterMul,GridWordMulAdd.postOwners,hxa,hxo]
      | inl j=>cases j with
        | mul j=>cases j <;> simp [mulSlot,owners,afterMul,GridWordMulAdd.postOwners,hys,hyo,hyx,sy]
        | running=>simp [mulSlot,owners,afterMul,GridWordMulAdd.postOwners,hso]
        | result=>simp [mulSlot,owners,afterMul,GridWordMulAdd.postOwners]
        | work=>rfl
        | addPacket=>rfl
        | addScratch=>rfl
    · have h (j:GridWordMulAdd.Bank):k≠mulSlot m b j:=fun he=>hk ⟨j,he.symm⟩
      have hframe:=hf k h
      cases k with
      | inr k=>exact hframe
      | inl k=>
        have hx:k≠arg b:=fun he=>h (.inr ()) (congrArg Sum.inl he)
        have hs:k≠.scratch:=fun he=>h (.inl .running) (congrArg Sum.inl he)
        have ho:k≠result b:=fun he=>h (.inl .result) (congrArg Sum.inl he)
        simpa [cfg,owners,afterMul,Function.update_of_ne hx,Function.update_of_ne hs,Function.update_of_ne ho] using hframe
  exact ⟨1+t,by omega,v,ticks_join (ticks_one hrst) (he ▸ hz)⟩

def coeff (m:Mode) (B RT:ℕ) (side:Bool):ℕ:=
  match m,side with
  | .unit,_=>1
  | .cross,false=>RT | .cross,true=>B
  | .vanish,false=>0 | .vanish,true=>1
def initial (w n den B RT:ℕ):Words
  | .num=>bits w n | .den=>bits w den | .RT=>bits w RT | .B=>bits w B
  | .zero=>bits w 0 | .one=>bits w 1 | _=>[]
def output (m:Mode) (w n den B RT:ℕ):Words
  | .numOut=>bits w (n*coeff m B RT false) | .denOut=>bits w (den*coeff m B RT true)
  | .RT=>bits w RT | .B=>bits w B | .zero=>bits w 0 | .one=>bits w 1 | _=>[]

theorem encoded (m:Mode) (w n den B RT:ℕ) (r:Reg)
    (hn:n<2^w) (hd:den<2^w) (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hp:n*coeff m B RT false<2^w) (hq:den*coeff m B RT true<2^w):
    ∃ t≤40*w^2+58*w+37,∃ v,Ticks (TM2.step (machine m)) t
      (cfg (some (.copy false .take)) r (initial w n den B RT))
      (cfg none v (output m w n den B RT)):=by
  let W0:=initial w n den B RT
  let W1:=afterCopy W0
  let W2:=afterMul false W1 w n (coeff m B RT false)
  let W3:=afterCopy W2
  let W4:=afterMul true W3 w den (coeff m B RT true)
  have h₁:Ticks (TM2.step (machine m)) (2*w+3) (cfg (some (.copy false .take)) r W0)
      (cfg (some (.reset false)) none W1):=by
    simpa [W0,W1,initial,bits_length] using copy_run m false W0 r (by rfl)
  have hy:W1 (factor m false)=bits w (coeff m B RT false):=by cases m <;> rfl
  have hy':coeff m B RT false<2^w:=by cases m <;> simp only [coeff] <;> omega
  obtain ⟨t2,ht2,v2,h₂⟩:=mul_run m false W1 none w n (coeff m B RT false) rfl hy rfl rfl hn hy' hp
  have h₃:Ticks (TM2.step (machine m)) (2*w+3) (cfg (some (.copy true .take)) v2 W2)
      (cfg (some (.reset true)) none W3):=by
    simpa [W2,W1,W0,W3,afterMul,afterCopy,arg,result,initial,bits_length] using copy_run m true W2 v2 (by rfl)
  have hz:W3 (factor m true)=bits w (coeff m B RT true):=by cases m <;> rfl
  have hz':coeff m B RT true<2^w:=by cases m <;> simp only [coeff] <;> omega
  obtain ⟨t4,ht4,v4,h₄⟩:=mul_run m true W3 none w den (coeff m B RT true) rfl hz rfl rfl hd hz' hq
  have he:W4=output m w n den B RT:=by
    funext j;cases j <;> simp [W4,W3,W2,W1,W0,afterMul,afterCopy,arg,result,initial,output]
  have h₅:TM2.step (machine m) (cfg (some .done) v4 W4)=
      some (cfg none v4 (output m w n den B RT)):=by rw [he];rfl
  exact ⟨_,by omega,v4,ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) (ticks_one h₅)⟩

end SharpSparseBases.Algorithm.Binary.GridAtomScale
