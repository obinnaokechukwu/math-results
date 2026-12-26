module
public import SharpSparseBases.AlgorithmMachineAxisDenomWire
public import SharpSparseBases.AlgorithmMachineMultiplierProductLoop
public import SharpSparseBases.AlgorithmMachineCopyWord
import Mathlib.Tactic
/-! Actual common denominator from the literal retained axis-denominator
stream. Paid copy of the stream supplies the ordinary repeated product;
the original stream remains in place for all subsequent selected
numerators. A raw width-matched one word is the only seed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AxisDenomProduct
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | child (b:MultiplierProduct.Bank) | source | saved | rev deriving DecidableEq, Repr, Fintype
inductive Phase | copy (p:CopyWord.Phase) | product (p:MultiplierProduct.Phase) | done deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def copySlot:CopyWord.Bank→Bank | .source=>.source | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>.child MultiplierProduct.stream
def copyLayout:Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def productLayout:Layout MultiplierProduct.Alphabet Alphabet:=
  ⟨⟨Bank.child,fun _ _ h=>Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.product .next) (CopyWord.machine p)
  | .product p=>relocate productLayout Phase.product (fun _=>.done) (MultiplierProduct.machine p)
  | .done=>.halt
def owners (source stream seed out:List Bool):Bank→List Bool
  | .source=>source | .child b=>MultiplierProduct.owners seed [] [] stream out b | _=>[]
def cfg (p:Option Phase) (v:Register) (source stream seed out:List Bool):Cfg:=⟨p,v,owners source stream seed out⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact CopyWord.stack_calls p
  | product p=>rw [machine,relocate_calls];exact (MultiplierProduct.stack_calls p).trans (by decide)
  | done=>decide
theorem liftExact {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:K=>Bool) P Register} {v:Register} {s:K→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step machine) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code h ha
  have H:t=b:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hb k
      have hmap:(t (e.slot k)).map (e.symbols k).symm=(b (e.slot k)).map (e.symbols k).symm:=e1.trans e2.symm
      have H:=congrArg (List.map (e.symbols k)) hmap
      simpa [List.map_map,Function.comp_def] using H
    · have hw:∀k,j≠e.slot k:=fun k hk=>hj ⟨k,hk⟩
      exact (hframe j hw).trans (hf j hw).symm
  rw [H] at ht
  exact ht


theorem copyRun (source seed:List Bool):
    Ticks (TM2.step machine) (3*source.length+4)
      (cfg (some (.copy (.read false))) none source [] seed [])
      (cfg (some (.product .next)) none source source seed []):=by
  apply liftExact copyLayout Phase.copy (fun _=>.product .next) CopyWord.machine (fun _=>rfl)
    (CopyWord.encoded_forward_copy source none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j with
    | child b=>cases b with
      | inl b=>cases b <;> rfl
      | inr b=>cases b <;> first | rfl | exact (hj .forwardCopy rfl).elim
    | _=>rfl

theorem productRun (w:ℕ) (ds:List ℕ) (hw:0<w) (hd:∀y∈ds,0<y ∧ y<2^w) (hprod:ds.prod<2^w):
    ∃n≤ds.length*(20*w^2+21*w+9)+w+3,Ticks (TM2.step machine) n
      (cfg (some (.product .next)) none (MultiplierProduct.wire w ds) (MultiplierProduct.wire w ds) (bits w 1).reverse [])
      (cfg (some .done) none (MultiplierProduct.wire w ds) [] [] (bits w ds.prod)):=by
  have hx:1<2^w:=by simpa using Nat.pow_lt_pow_right (show 1<2 by decide) hw
  obtain ⟨n,hn,h⟩:=MultiplierProduct.encoded w 1 ds hx hd (by simpa using hprod)
  simp only [Nat.one_mul] at h
  refine ⟨n,hn,?_⟩
  apply liftExact productLayout Phase.product (fun _=>.done) MultiplierProduct.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _ = _;rw [List.map_id];rfl
  · funext k;change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj;cases j with
    | child b=>exact (hj b rfl).elim
    | _=>rfl

theorem encoded_product (w:ℕ) (ds:List ℕ) (hw:0<w) (hd:∀y∈ds,0<y ∧ y<2^w) (hprod:ds.prod<2^w):
    ∃n≤3*(MultiplierProduct.wire w ds).length+4+ds.length*(20*w^2+21*w+9)+w+4,
      Ticks (TM2.step machine) n
        (cfg (some (.copy (.read false))) none (MultiplierProduct.wire w ds) [] (bits w 1).reverse [])
        (cfg none none (MultiplierProduct.wire w ds) [] [] (bits w ds.prod)):=by
  have h1:=copyRun (MultiplierProduct.wire w ds) (bits w 1).reverse
  obtain ⟨n,hn,h2⟩:=productRun w ds hw hd hprod
  have h3:TM2.step machine (cfg (some .done) none (MultiplierProduct.wire w ds) [] [] (bits w ds.prod))=
    some (cfg none none (MultiplierProduct.wire w ds) [] [] (bits w ds.prod)):=rfl
  exact ⟨_,by omega,ticks_join (ticks_join h1 h2) (ticks_one h3)⟩

end SharpSparseBases.Algorithm.Binary.AxisDenomProduct
