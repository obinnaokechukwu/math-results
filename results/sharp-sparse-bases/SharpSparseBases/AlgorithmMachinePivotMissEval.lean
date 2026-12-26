module
public import SharpSparseBases.AlgorithmMachinePivotFactorWire
public import SharpSparseBases.AlgorithmMachinePivotMissProduct
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotMissEval
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | wire (b:PivotFactorWire.Bank) | prod (b:MultiplierProduct.Bank)
deriving DecidableEq, Repr, Fintype
inductive Phase | wire (p:PivotFactorWire.Phase) | prod (p:MultiplierProduct.Phase) | done
deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def wireSlot:PivotFactorWire.Bank→Bank
  | .out=>.prod MultiplierProduct.stream
  | b=>.wire b
def wireLayout:Layout PivotFactorWire.Alphabet Alphabet:=
  ⟨⟨wireSlot,by intro a b h;cases a <;> cases b <;> simp_all [wireSlot]⟩,fun _=>Equiv.refl Bool⟩
def prodLayout:Layout MultiplierProduct.Alphabet Alphabet:=
  ⟨⟨Bank.prod,fun _ _ h=>Bank.prod.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .wire p=>relocate wireLayout Phase.wire (fun _=>.prod .next) (PivotFactorWire.machine p)
  | .prod p=>relocate prodLayout Phase.prod (fun _=>.done) (MultiplierProduct.machine p)
  | .done=>.halt
def owners (words:Bool→List Bool) (flags stream seed out:List Bool):Bank→List Bool
  | .wire b=>PivotFactorWire.owners words flags [] [] b
  | .prod b=>MultiplierProduct.owners seed [] [] stream out b
def cfg (q:Option Phase) (v:Register) (words:Bool→List Bool) (flags stream seed out:List Bool):Cfg:=
  ⟨q,v,owners words flags stream seed out⟩
theorem stack_calls (q:Phase):stackCalls (machine q)≤4:=by
  cases q with
  | wire p=>rw [machine,relocate_calls];exact PivotFactorWire.stack_calls p
  | prod p=>rw [machine,relocate_calls];exact (MultiplierProduct.stack_calls p).trans (by decide)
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

theorem wireRun (words:Bool→List Bool) (flags seed:List Bool) (w:ℕ) (hw:∀b,(words b).length=w):
    Ticks (TM2.step machine) (flags.length*(2*w+4)+1+(PivotFactorWire.records words flags).length+3)
      (cfg (some (.wire .next)) none words flags [] seed [])
      (cfg (some (.prod .next)) none words [] (PivotFactorWire.records words flags++[false]) seed []):=by
  apply liftExact wireLayout Phase.wire (fun _=>.prod .next) PivotFactorWire.machine (fun _=>rfl)
    (PivotFactorWire.encoded_wire words flags w hw)
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj
    cases j with
    | wire b=>cases b <;> first | rfl | exact (hj .flags rfl).elim
    | prod b=>cases b with
      | inl b=>cases b <;> rfl
      | inr b=>cases b <;> first | rfl | exact (hj .out rfl).elim

theorem productRun (words:Bool→List Bool) (w s:ℕ) (ys:List ℕ)
    (hs:1≤s) (h1:1<2^w) (hcap:s<2^w) (hy:∀y∈ys,y≤s) (hpow:s^ys.length<2^w):
    ∃n≤ys.length*(20*w^2+21*w+9)+w+3,
      Ticks (TM2.step machine) n
      (cfg (some (.prod .next)) none words [] (MultiplierProduct.wire w ys) (bits w 1).reverse [])
      (cfg (some .done) none words [] [] [] (bits w ys.prod)):=by
  obtain ⟨n,hn,hr⟩:=MultiplierProduct.encoded_bounded w 1 s ys hs h1 hcap hy (by simpa using hpow)
  rw [Nat.one_mul] at hr
  refine ⟨n,hn,?_⟩
  apply liftExact prodLayout Phase.prod (fun _=>.done) MultiplierProduct.machine (fun _=>rfl) hr
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];rfl
  · funext b;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with | wire b=>rfl | prod b=>exact (hj b rfl).elim

def rawWords (w s:ℕ):Bool→List Bool:=fun b=>bits w (if b then s-1 else s)
def factors (s:ℕ) (flags:List Bool):List ℕ:=flags.map fun b=>if b then s-1 else s

theorem wire_exact (w s:ℕ) (flags:List Bool):
    PivotFactorWire.records (rawWords w s) flags++[false]=MultiplierProduct.wire w (factors s flags):=by
  unfold PivotFactorWire.records MultiplierProduct.wire factors
  simp [rawWords,List.flatMap_def,List.map_map,Function.comp_def,MultiplierWordEmit.record]

theorem encoded_raw (w s:ℕ) (flags:List Bool) (hs:0<s) (h1:1<2^w) (hcap:s<2^w) (hpow:s^flags.length<2^w):
    let words:=rawWords w s
    let ys:=factors s flags
    ∃n≤flags.length*(2*w+4)+1+(PivotFactorWire.records words flags).length+3+
      flags.length*(20*w^2+21*w+9)+w+4,
      Ticks (TM2.step machine) n
      (cfg (some (.wire .next)) none words flags [] (bits w 1).reverse [])
      (cfg none none words [] [] [] (bits w ys.prod)):=by
  intro words ys
  have hW:∀b,(words b).length=w:=by intro b;simp [words,rawWords,bits_length]
  have hw:=wireRun words flags (bits w 1).reverse w hW
  rw [wire_exact w s flags] at hw
  have hy:∀y∈ys,y≤s:=by
    intro y hy
    obtain ⟨b,_,rfl⟩:=List.mem_map.mp hy
    cases b <;> simp
  obtain ⟨n,hn,hr⟩:=productRun words w s ys hs h1 hcap hy (by simpa [ys,factors] using hpow)
  have hlast:TM2.step machine (cfg (some .done) none words [] [] [] (bits w ys.prod))=
    some (cfg none none words [] [] [] (bits w ys.prod)):=rfl
  refine ⟨_,?_,ticks_join (ticks_join hw hr) (ticks_one hlast)⟩
  have hlen:ys.length=flags.length:=by simp [ys,factors]
  rw [hlen] at hn
  omega

theorem encoded_source_miss {C:ℕ} (w s:ℕ) (ms:List (Finset (Fin C))) (a:Fin C)
    (hs:0<s) (h1:1<2^w) (hcap:s<2^w) (hpow:s^ms.length<2^w):
    let flags:=ms.map (fun M=>decide (a∈M))
    let words:=rawWords w s
    ∃n≤flags.length*(2*w+4)+1+(PivotFactorWire.records words flags).length+3+
      flags.length*(20*w^2+21*w+9)+w+4,
      Ticks (TM2.step machine) n
      (cfg (some (.wire .next)) none words flags [] (bits w 1).reverse [])
      (cfg none none words [] [] [] (bits w (PivotInteger.missNum s ms a))) :=by
  intro flags words
  obtain ⟨n,hn,hr⟩:=encoded_raw w s flags hs h1 hcap (by simpa [flags] using hpow)
  have he:factors s flags=PivotInteger.missFactors s ms a:=by simp [flags,factors,PivotInteger.missFactors,List.map_map,Function.comp_def]
  rw [he,show (PivotInteger.missFactors s ms a).prod=PivotInteger.missNum s ms a from (PivotInteger.missNum_as_product s ms a).symm] at hr
  exact ⟨n,hn,hr⟩
end SharpSparseBases.Algorithm.Binary.PivotMissEval
