module
public import SharpSparseBases.AlgorithmMachineTwoResidualBlock

/-! Consume one row of actual target blocks and a working residual
bitmap. Literal blocks kept in reverse output; row union accumulates
only retained targets. Original unary width remains physical. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoResidualRow
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | mask | child (j:TwoResidualBlock.Bank) deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | head | block (sel:Bool) (p:TwoResidualBlock.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def layout:Layout TwoResidualBlock.Alphabet Alphabet:=
  ⟨⟨Bank.child,fun _ _ h=>Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .head=>.pop .mask (fun _ b=>b) (.branch Option.isSome
      (.branch (·=some true) (.load (fun _=>none) (.goto fun _=>.block true (.copy .take)))
       (.load (fun _=>none) (.goto fun _=>.block false (.copy .take)))) (.goto fun _=>.done))
  | .block sel p=>relocate layout (Phase.block sel) (fun _=>.head) (TwoResidualBlock.machine sel p)
  | .done=>.halt
def owners (mask src width union out:List Bool):Bank→List Bool
  | .mask=>mask | .child j=>TwoResidualBlock.owners src width [] union [] out j
def cfg (q:Option Phase) (mask src width union out:List Bool):Cfg:=⟨q,none,owners mask src width union out⟩
theorem calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | block sel p=>rw [machine,relocate_calls];exact TwoResidualBlock.calls sel p
  | _=>decide
set_option linter.unusedSimpArgs false in
theorem one (sel:Bool) (mask block union tail out:List Bool) (h:block.length=union.length):
    let width:=List.replicate block.length false
    Ticks (TM2.step machine) (1+TwoResidualBlock.price sel block.length)
      (cfg (some .head) (sel::mask) (block++tail) width union out)
      (cfg (some .head) mask tail width (if sel then List.zipWith (·||·) block union else union)
        (if sel then block.reverse++out else out)):=by
  intro width
  have h1:TM2.step machine (cfg (some .head) (sel::mask) (block++tail) width union out)=
      some (cfg (some (.block sel (.copy .take))) mask (block++tail) width union out):=by
    cases sel <;> simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update] <;>
      (funext j;cases j <;> rfl)
  have h2:=TwoResidualBlock.encoded sel block union tail out h
  have hr:Related layout (Phase.block sel) (fun _=>.head)
      (TwoResidualBlock.cfg (some (.copy .take)) none (block++tail) width [] union [] out)
      (cfg (some (.block sel (.copy .take))) mask (block++tail) width union out):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    change (TwoResidualBlock.owners (block++tail) width [] union [] out j).map id = _
    simp [TwoResidualBlock.cfg]
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next layout (Phase.block sel) (fun _=>.head)
      (TwoResidualBlock.machine sel) machine (fun _=>rfl) h2 hr
  have e:z=owners mask tail width (if sel then List.zipWith (·||·) block union else union)
      (if sel then block.reverse++out else out):=by
    funext j;cases j with
    | mask=>exact hf _ (by intro k e;cases e)
    | child j=>
      have hh:=congrFun hp j
      change (z (.child j)).map id= _ at hh
      simpa [owners] using hh
  subst z
  exact ticks_join (ticks_one h1) hz
theorem finish (src width union out:List Bool):
    Ticks (TM2.step machine) 2 (cfg (some .head) [] src width union out)
      (cfg none [] src width union out):=by
  have h:TM2.step machine (cfg (some .head) [] src width union out)=some (cfg (some .done) [] src width union out):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners]
  exact ticks_join (ticks_one h) (ticks_one rfl)
def keep (ms:List Bool) (bs:List (List Bool)):List (List Bool):=
  ((ms.zip bs).filter Prod.fst).map Prod.snd
def rowUnion (bs:List (List Bool)) (u:List Bool):List Bool:=
  bs.foldl (fun a b=>List.zipWith (·||·) b a) u
theorem rowUnion_length (bs:List (List Bool)) (u:List Bool) (N:ℕ)
    (hu:u.length=N) (hb:∀ b∈bs,b.length=N): (rowUnion bs u).length=N:=by
  induction bs generalizing u with
  | nil=>exact hu
  | cons b bs ih=>
    apply ih
    · simp [List.length_zipWith,hu,hb b (by simp)]
    · intro z hz;exact hb z (by simp [hz])
theorem all (ms:List Bool) (bs:List (List Bool)) (N:ℕ) (union tail out:List Bool)
    (hm:ms.length=bs.length) (hu:union.length=N) (hb:∀ b∈bs,b.length=N):
    ∃ n≤ms.length*(4*N+8)+2,
      Ticks (TM2.step machine) n
        (cfg (some .head) ms (bs.flatten++tail) (List.replicate N false) union out)
        (cfg none [] tail (List.replicate N false) (rowUnion (keep ms bs) union)
           ((keep ms bs).flatten.reverse++out)):=by
  induction ms generalizing bs union out with
  | nil=>
    have e:bs=[]:=List.length_eq_zero_iff.mp (by simpa using hm.symm)
    subst bs
    exact ⟨2,by simp,by simpa [keep,rowUnion] using finish tail (List.replicate N false) union out⟩
  | cons sel ms ih=>
    cases bs with
    | nil=>simp at hm
    | cons b bs=>
      have hmb:ms.length=bs.length:=by simpa using hm
      have hbl:b.length=N:=hb b (by simp)
      have hbs:∀ z∈bs,z.length=N:=fun z hz=>hb z (by simp [hz])
      have h1:=one sel ms b union (bs.flatten++tail) out (hbl.trans hu.symm)
      cases sel
      · obtain ⟨n,hn,h2⟩:=ih bs union out hmb hu hbs
        refine ⟨1+TwoResidualBlock.price false N+n,?_,?_⟩
        · simp [TwoResidualBlock.price,List.length_cons,Nat.add_mul];omega
        · simpa [keep,rowUnion,hbl,List.append_assoc] using ticks_join (by simpa [hbl] using h1) h2
      · have hl:(List.zipWith (·||·) b union).length=N:=by simp [List.length_zipWith,hbl,hu]
        obtain ⟨n,hn,h2⟩:=ih bs (List.zipWith (·||·) b union) (b.reverse++out) hmb hl hbs
        refine ⟨1+TwoResidualBlock.price true N+n,?_,?_⟩
        · simp [TwoResidualBlock.price,List.length_cons,Nat.add_mul];omega
        · simpa [keep,rowUnion,hbl,List.append_assoc,List.reverse_append] using ticks_join (by simpa [hbl] using h1) h2
end SharpSparseBases.Algorithm.Binary.TwoResidualRow
