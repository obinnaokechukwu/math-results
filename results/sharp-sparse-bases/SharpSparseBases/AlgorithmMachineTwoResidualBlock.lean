module
public import SharpSparseBases.AlgorithmMachineCompactCopy
public import SharpSparseBases.AlgorithmMachineReverseMove

/-! Filter one actual dense target block. A false residual bit removes
the N input cells. A true bit physically retains them in reverse
output, while accumulating the exact row-wise Boolean union. The
unary block width is copied and retained. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoResidualBlock
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | source | width | count | unionWord | unionRev | output | copyWork deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | copy (p:CompactCopy.Phase) | next | restore (p:ReverseMove.Phase) | done | error deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def copySlot:CompactCopy.Bank→Bank
  | .source=>.width | .work=>.copyWork | .out=>.count
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def restoreSlot:ReverseMove.Bank→Bank
  | .word=>.unionRev | .out=>.unionWord
def restoreLayout:Layout ReverseMove.Alphabet Alphabet:=⟨⟨restoreSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine (selected:Bool):Phase→Stmt
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.next) (CompactCopy.machine p)
  | .next=>.pop .count (fun _ x=>x) (.branch Option.isSome
      (.pop .source (fun _ b=>b) (.branch Option.isSome
        (if selected then .push .output (fun b=>b.getD false)
            (.pop .unionWord (fun a b=>some (a.getD false || b.getD false))
              (.push .unionRev (fun a=>a.getD false) (go .next)))
         else go .next) (go .error)))
      (go (if selected then .restore .move else .done)))
  | .restore p=>relocate restoreLayout Phase.restore (fun _=>.done) (ReverseMove.machine p)
  | .done | .error=>.halt
def owners (src width count unionWord unionRev out:List Bool):Bank→List Bool
  | .source=>src | .width=>width | .count=>count | .unionWord=>unionWord | .unionRev=>unionRev | .output=>out | .copyWork=>[]
def cfg (q:Option Phase) (r:Register) (src width count unionWord unionRev out:List Bool):Cfg:=
  ⟨q,r,owners src width count unionWord unionRev out⟩
theorem calls (sel:Bool) (p:Phase):stackCalls (machine sel p)≤5:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | restore p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | next=>cases sel <;> decide
  | _=>simp [machine,stackCalls]

theorem copy_run (sel:Bool) (src width union out:List Bool):
    Ticks (TM2.step (machine sel)) (2*width.length+3)
      (cfg (some (.copy .take)) none src width [] union [] out)
      (cfg (some .next) none src width width union [] out):=by
  have h:=CompactCopy.encoded_copy width [] none
  simp only [List.append_nil] at h
  have hr:Related copyLayout Phase.copy (fun _=>.next) (CompactCopy.cfg .take none width [] [])
      (cfg (some (.copy .take)) none src width [] union [] out):=by
    refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners]
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.next) CompactCopy.machine (machine sel) (fun _=>rfl) h hr
  have he:z=owners src width width union [] out:=by
    funext j;cases j with
    | count=>have h:=congrFun hp .out;change (z .count).map id=width at h;simpa [owners] using h
    | width=>have h:=congrFun hp .source;change (z .width).map id=width at h;simpa [owners] using h
    | copyWork=>have h:=congrFun hp .work;change (z .copyWork).map id=[] at h;simpa [owners] using h
    | _=>exact hf _ (by intro k e;cases k <;> cases e)
  subst z;exact hz

set_option linter.unusedSimpArgs false in
theorem selected_run (block union tail width rev out:List Bool) (r:Register) (hl:block.length=union.length):
    Ticks (TM2.step (machine true)) (block.length+1)
      (cfg (some .next) r (block++tail) width (List.replicate block.length false) union rev out)
      (cfg (some (.restore .move)) none tail width [] [] ((List.zipWith (·||·) block union).reverse++rev) (block.reverse++out)):=by
  induction block generalizing union rev out r with
  | nil=>
    have e:union=[]:=List.length_eq_zero_iff.mp hl.symm
    subst union
    apply ticks_one;simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update,go]
  | cons b bs ih=>
    cases union with
    | nil=>simp at hl
    | cons u us=>
      have hlen:bs.length=us.length:=by simpa using hl
      have h:TM2.step (machine true)
        (cfg (some .next) r ((b::bs)++tail) width (List.replicate (b::bs).length false) (u::us) rev out)=
        some (cfg (some .next) (some (b||u)) (bs++tail) width (List.replicate bs.length false) us ((b||u)::rev) (b::out)):=by
          simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update,go,List.replicate_succ]
          funext j;cases j <;> rfl
      have hh:=ih us ((b||u)::rev) (b::out) (some (b||u)) hlen
      simpa [List.reverse_cons,List.zipWith_cons_cons,List.append_assoc] using Ticks.cons h hh
set_option linter.unusedSimpArgs false in
theorem skipped_run (block union tail width out:List Bool) (r:Register):
    Ticks (TM2.step (machine false)) (block.length+1)
      (cfg (some .next) r (block++tail) width (List.replicate block.length false) union [] out)
      (cfg (some .done) none tail width [] union [] out):=by
  induction block generalizing r with
  | nil=>apply ticks_one;simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update,go]
  | cons b bs ih=>
    have h:TM2.step (machine false)
      (cfg (some .next) r ((b::bs)++tail) width (List.replicate (b::bs).length false) union [] out)=
      some (cfg (some .next) (some b) (bs++tail) width (List.replicate bs.length false) union [] out):=by
        simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update,go,List.replicate_succ]
        funext j;cases j <;> rfl
    simpa using Ticks.cons h (ih (some b))

theorem restore_run (src width rev out:List Bool):
    Ticks (TM2.step (machine true)) (rev.length+2)
      (cfg (some (.restore .move)) none src width [] [] rev out)
      (cfg (some .done) none src width [] rev.reverse [] out):=by
  have h:=ReverseMove.encoded rev [] none
  simp only [List.append_nil] at h
  have hr:Related restoreLayout Phase.restore (fun _=>.done) (ReverseMove.cfg (some .move) none rev [])
      (cfg (some (.restore .move)) none src width [] [] rev out):=by
    refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,restoreLayout,restoreSlot,cfg,owners,ReverseMove.cfg,ReverseMove.owners]
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next restoreLayout Phase.restore (fun _=>.done) ReverseMove.machine (machine true) (fun _=>rfl) h hr
  have e:z=owners src width [] rev.reverse [] out:=by
    funext j;cases j with
    | unionWord=>have h:=congrFun hp .out;change (z .unionWord).map id=rev.reverse at h;simpa [owners] using h
    | unionRev=>have h:=congrFun hp .word;change (z .unionRev).map id=[] at h;simpa [owners] using h
    | _=>exact hf _ (by intro k e;cases k <;> cases e)
  subst z;exact hz

def price (sel:Bool) (N:ℕ):ℕ:=if sel then 4*N+7 else 3*N+5
theorem encoded (sel:Bool) (block union tail out:List Bool) (h:block.length=union.length):
    let width:=List.replicate block.length false
    Ticks (TM2.step (machine sel)) (price sel block.length)
      (cfg (some (.copy .take)) none (block++tail) width [] union [] out)
      (cfg none none tail width [] (if sel then List.zipWith (·||·) block union else union) []
        (if sel then block.reverse++out else out)):=by
  intro width
  have h1:=copy_run sel (block++tail) width union out
  change Ticks _ _ _ _ at h1
  cases sel
  · have h2:=skipped_run block union tail width out none
    have h3:Ticks (TM2.step (machine false)) 1 (cfg (some .done) none tail width [] union [] out)
       (cfg none none tail width [] union [] out):=ticks_one rfl
    have hh:=ticks_join (ticks_join h1 h2) h3
    simp [width,price] at hh ⊢
    convert hh using 1;omega
  · have h2:=selected_run block union tail width [] out none h
    simp only [List.append_nil] at h2
    have h3:=restore_run tail width (List.zipWith (·||·) block union).reverse (block.reverse++out)
    simp only [List.reverse_reverse,List.length_reverse,List.length_zipWith,Nat.min_eq_left (by omega : block.length≤union.length)] at h3
    have h4:Ticks (TM2.step (machine true)) 1
      (cfg (some .done) none tail width [] (List.zipWith (·||·) block union) [] (block.reverse++out))
      (cfg none none tail width [] (List.zipWith (·||·) block union) [] (block.reverse++out)):=ticks_one rfl
    have hh:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
    simp [width,price] at hh ⊢
    convert hh using 1;omega
end SharpSparseBases.Algorithm.Binary.TwoResidualBlock
