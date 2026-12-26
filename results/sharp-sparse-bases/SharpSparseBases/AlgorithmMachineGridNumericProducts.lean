module
public import SharpSparseBases.AlgorithmMachineLocalAddressPrice
public import SharpSparseBases.AlgorithmMachineCompactCopy
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridNumericProducts
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank (K:ℕ)
 | count (i:Fin K) | targets | acc (b:Bool) | digit (i:Fin K)
 | chainWork | tmp | copyWork | mulWork | zero | markWidth | templateWidth
deriving DecidableEq,Fintype
inductive Phase (K:ℕ)
 | seed | chain (p:LocalAddressChain.Phase K)
 | copy (isMark:Bool) (p:CompactCopy.Phase)
 | mul (isMark:Bool) (p:LocalUnaryAddress.Phase) | done
deriving DecidableEq,Fintype
abbrev Alphabet {K:ℕ} (_:Bank K):=Bool
abbrev Reg:=Option Bool
abbrev Stmt K:=TM2.Stmt (Alphabet (K:=K)) (Phase K) Reg
abbrev Cfg K:=TM2.Cfg (Alphabet (K:=K)) (Phase K) Reg
def tokens (n:ℕ):List Bool:=List.replicate n false
def LOwner {K:ℕ} (hK:0<K):Bank K:=.acc (LocalAddressChain.ownerFrom ⟨0,hK⟩ false)
def Nidx {K:ℕ} (hK:0<K):Fin K:=⟨K-1,by omega⟩
def chainSlot {K:ℕ}:LocalAddressChain.Bank K→Bank K
 | .acc b=>.acc b | .radix j=>.count j | .digit j=>.digit j | .scratch=>.chainWork
def chainLayout {K:ℕ}:Layout (LocalAddressChain.Alphabet (K:=K)) (Alphabet (K:=K)):=⟨⟨chainSlot,by intro k l h;cases k <;> cases l <;> simp_all [chainSlot]⟩,fun _=>Equiv.refl Bool⟩
def copySlot {K:ℕ} (hK:0<K) (b:Bool):CompactCopy.Bank→Bank K
 | .source=>if b then LOwner hK else .count (Nidx hK)
 | .work=>.copyWork | .out=>.tmp
def copyLayout {K:ℕ} (hK:0<K) (b:Bool):Layout CompactCopy.Alphabet (Alphabet (K:=K)):=⟨⟨copySlot hK b,by intro k l h;cases b <;> cases k <;> cases l <;> simp_all [copySlot,LOwner]⟩,fun _=>Equiv.refl Bool⟩
def mulSlot {K:ℕ} (b:Bool):LocalUnaryAddress.Bank→Bank K
 | .prefix=>.tmp | .radix=>.targets | .digit=>.zero | .scratch=>.mulWork
 | .output=>if b then .markWidth else .templateWidth
def mulLayout {K:ℕ} (b:Bool):Layout LocalUnaryAddress.Alphabet (Alphabet (K:=K)):=⟨⟨mulSlot b,by intro k l h;cases b <;> cases k <;> cases l <;> simp_all [mulSlot]⟩,fun _=>Equiv.refl Bool⟩
def mulNext {K:ℕ} (b:Bool):Phase K:=if b then .copy false .take else .done
def machine {K:ℕ} (hK:0<K):Phase K→Stmt K
 | .seed=>.push (.acc false) (fun _=>false) (.goto fun _=>.chain (.run ⟨0,hK⟩ false .outer))
 | .chain p=>relocate chainLayout Phase.chain (fun _=>.copy true .take) (LocalAddressChain.machine p)
 | .copy b p=>relocate (copyLayout hK b) (.copy b) (fun _=>.mul b .outer) (CompactCopy.machine p)
 | .mul b p=>relocate (mulLayout b) (.mul b) (fun _=>mulNext b) (LocalUnaryAddress.machine p)
 | .done=>.halt
def owners {K:ℕ} (r:Fin K→ℕ) (C:ℕ) (active:Bool) (p M NC:ℕ):Bank K→List Bool
 | .count i=>tokens (r i) | .targets=>tokens C | .acc b=>if b=active then tokens p else []
 | .markWidth=>tokens M | .templateWidth=>tokens NC | _=>[]
def cfg {K:ℕ} (q:Option (Phase K)) (v:Reg) (r:Fin K→ℕ) (C:ℕ) (active:Bool) (p M NC:ℕ):Cfg K:=⟨q,v,owners r C active p M NC⟩
theorem stack_calls {K:ℕ} (hK:0<K) (p:Phase K):stackCalls (machine hK p)≤3:=by
  cases p with
  | chain p=>rw [machine,relocate_calls];exact LocalAddressChain.stack_calls p
  | copy b p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | mul b p=>rw [machine,relocate_calls];exact LocalUnaryAddress.stack_calls p
  | seed | done=>simp [machine,stackCalls]
theorem zero_address (ns:List ℕ):LocalDense.address ns (List.replicate ns.length 0)=0:=by
  induction ns with
  | nil=>rfl
  | cons x xs ih=>simp [LocalDense.address,List.replicate_succ,ih]
theorem product_value {K:ℕ} (hK:0<K) (r:Fin K→ℕ):
    LocalAddressChain.resultFrom ⟨0,hK⟩ 1 r (fun _=>0)=(List.ofFn r).prod:=by
  rw [LocalAddressChain.resultFrom_address]
  simp [List.ofFn_const]
  simpa using zero_address (List.ofFn r)
def L {K:ℕ} (r:Fin K→ℕ):ℕ:=(List.ofFn r).prod
def chainPrice {K:ℕ} (hK:0<K) (r:Fin K→ℕ):ℕ:=LocalAddressChain.priceFrom ⟨0,hK⟩ 1 r (fun _=>0)
def mulPrice (a C:ℕ):ℕ:=2*a+3+a*(2*C+3)+4
set_option linter.unusedSimpArgs false in
theorem chain_run {K:ℕ} (hK:0<K) (r:Fin K→ℕ) (C:ℕ) (v:Reg):
    Ticks (TM2.step (machine hK)) (chainPrice hK r+2)
      (cfg (some .seed) v r C false 0 0 0)
      (cfg (some (.copy true .take)) none r C (LocalAddressChain.ownerFrom ⟨0,hK⟩ false) (L r) 0 0):=by
  let s:=owners r C false 0 0 0
  let s':=owners r C false 1 0 0
  have h0:TM2.step (machine hK) (cfg (some .seed) v r C false 0 0 0)=some ⟨some (.chain (.run ⟨0,hK⟩ false .outer)),v,s'⟩:=by
    simp [TM2.step,TM2.stepAux,machine,cfg,s',owners,tokens]
    funext k;cases k with | acc b=>cases b <;> rfl | _=>rfl
  have hc:=LocalAddressChain.from_run (⟨0,hK⟩:Fin K) false 1 r (fun _=>0) v
  rw [product_value hK r] at hc
  have hend:TM2.step LocalAddressChain.machine (LocalAddressChain.cfg (.done (LocalAddressChain.ownerFrom ⟨0,hK⟩ false)) none (LocalAddressChain.ownerFrom ⟨0,hK⟩ false) (L r) r (fun _=>0))=some ⟨none,none,LocalAddressChain.owners (LocalAddressChain.ownerFrom ⟨0,hK⟩ false) (L r) r (fun _=>0)⟩:=rfl
  have hc':=ticks_join hc (ticks_one hend)
  have hr:Related chainLayout Phase.chain (fun _=>.copy true .take)
      (LocalAddressChain.cfg (.run ⟨0,hK⟩ false .outer) v false 1 r (fun _=>0)) ⟨some (.chain (.run ⟨0,hK⟩ false .outer)),v,s'⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (s' (chainSlot k)).map id=_;rw [List.map_id]
    cases k with | acc b=>cases b <;> rfl | _=>rfl
  obtain ⟨s1,h1,hp,hf⟩:=halt_to_next chainLayout Phase.chain (fun _=>.copy true .take) LocalAddressChain.machine (machine hK) (fun _=>rfl) hc' hr
  have he:s1=owners r C (LocalAddressChain.ownerFrom ⟨0,hK⟩ false) (L r) 0 0:=by
    funext k
    have get (j:LocalAddressChain.Bank K):s1 (chainSlot j)=LocalAddressChain.owners (LocalAddressChain.ownerFrom ⟨0,hK⟩ false) (L r) r (fun _=>0) j:=by
      have h:=congrFun hp j;change (s1 (chainSlot j)).map id=_ at h;simpa using h
    cases k with
    | count i=>exact get (.radix i)
    | acc b=>exact get (.acc b)
    | digit i=>exact get (.digit i)
    | chainWork=>exact get .scratch
    | targets | tmp | copyWork | mulWork | zero | markWidth | templateWidth=>rw [hf _ (by intro j;cases j <;> simp [chainSlot,chainLayout])];rfl
  subst s1
  have h:=ticks_join (ticks_one h0) h1
  convert h using 1 <;> simp [chainPrice,cfg,L,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] ; omega
set_option linter.unusedSimpArgs false in
theorem mul_run {K:ℕ} (hK:0<K) (r:Fin K→ℕ) (C:ℕ) (b:Bool) (M NC:ℕ)
    (he:if b then M=0 else NC=0) (v:Reg):
    let a:=if b then L r else r (Nidx hK)
    let active:=LocalAddressChain.ownerFrom ⟨0,hK⟩ false
    Ticks (TM2.step (machine hK)) (mulPrice a C)
      (cfg (some (.copy b .take)) v r C active (L r) M NC)
      (cfg (some (mulNext b)) none r C active (L r) (if b then a*C else M) (if b then NC else a*C)) :=by
  intro a active
  let s:=owners r C active (L r) M NC
  have hc:=CompactCopy.encoded_copy (tokens a) [] v
  have hr:Related (copyLayout hK b) ((@Phase.copy K) b) (fun _=>.mul b .outer) (CompactCopy.cfg .take v (tokens a) [] [])
      ⟨some (.copy b .take),v,s⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (s (copySlot hK b k)).map id=_;rw [List.map_id]
    cases k with
    | source=>cases b <;> simp [copySlot,a,s,owners,active,LOwner,CompactCopy.cfg,CompactCopy.owners]
    | work | out=>rfl
  obtain ⟨s0,h0,hp,hf⟩:=halt_to_next (copyLayout hK b) (Phase.copy b) (fun _=>.mul b .outer) CompactCopy.machine (machine hK) (fun _=>rfl) hc hr
  have hget (k:CompactCopy.Bank):s0 (copySlot hK b k)=CompactCopy.owners (tokens a) [] (tokens a) k:=by
    have h:=congrFun hp k;change (s0 (copySlot hK b k)).map id=_ at h;simpa using h
  have hframe:∀k,(∀j,k≠copySlot hK b j)→s0 k=s k:=hf
  have hm:=LocalUnaryAddress.unary_horner a C 0 [] none
  simp only [Nat.add_zero,List.append_nil,Nat.zero_mul] at hm
  have hr1:Related (mulLayout (K:=K) b) ((@Phase.mul K) b) (fun _=>mulNext b)
      (LocalUnaryAddress.cfg .outer none (tokens a) (tokens C) [] [] []) ⟨some (.mul b .outer),none,s0⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (s0 (mulSlot b k)).map id=_;rw [List.map_id]
    cases k with
    | «prefix»=>exact hget .out
    | radix=>rw [hframe _ (by intro j;cases b <;> cases j <;> simp [copySlot,mulSlot,LOwner])];rfl
    | digit | scratch=>rw [hframe _ (by intro j;cases b <;> cases j <;> simp [copySlot,mulSlot,LOwner])];rfl
    | output=>
      rw [hframe _ (by intro j;cases b <;> cases j <;> simp [copySlot,mulSlot,LOwner])]
      cases b <;> simp_all [s,owners,mulSlot,tokens,LocalUnaryAddress.cfg,LocalUnaryAddress.owners]
  obtain ⟨s1,h1,hp1,hf1⟩:=halt_to_next (mulLayout b) (Phase.mul b) (fun _=>mulNext b) LocalUnaryAddress.machine (machine hK) (fun _=>rfl) hm hr1
  have hget1 (k:LocalUnaryAddress.Bank):s1 (mulSlot b k)=LocalUnaryAddress.owners [] (tokens C) [] [] (tokens (a*C)) k:=by
    have h:=congrFun hp1 k;change (s1 (mulSlot b k)).map id=_ at h;rw [List.map_id] at h;exact h
  have hframe1:∀k,(∀j,k≠mulSlot b j)→s1 k=s0 k:=hf1
  let final:=owners r C active (L r) (if b then a*C else M) (if b then NC else a*C)
  have he1:s1=final:=by
    funext k
    by_cases hk:∃j,k=mulSlot b j
    · obtain ⟨j,rfl⟩:=hk;rw [hget1];cases b <;> cases j <;> rfl
    · rw [hframe1 _ (by intro j h;exact hk ⟨j,h⟩)]
      by_cases hk':∃j,k=copySlot hK b j
      · obtain ⟨j,rfl⟩:=hk'
        rw [hget]
        cases j with
        | source=>cases b <;> simp [copySlot,final,owners,active,LOwner,a,CompactCopy.owners]
        | work=>cases b <;> rfl
        | out=>exact False.elim (hk ⟨.«prefix»,rfl⟩)
      · rw [hframe _ (by intro j h;exact hk' ⟨j,h⟩)]
        cases k with
        | markWidth=>cases b <;> first | rfl | exact False.elim (hk ⟨.output,rfl⟩)
        | templateWidth=>cases b <;> first | rfl | exact False.elim (hk ⟨.output,rfl⟩)
        | count i | targets | acc b' | digit i | chainWork | tmp | copyWork | mulWork | zero=>rfl
  subst s1
  have ht:=ticks_join h0 h1
  convert ht using 1 <;> simp [mulPrice,final,cfg,owners,s,tokens,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem encoded {K:ℕ} (hK:0<K) (r:Fin K→ℕ) (C:ℕ) (v:Reg):
    Ticks (TM2.step (machine hK)) (chainPrice hK r+2+mulPrice (L r) C+mulPrice (r (Nidx hK)) C+1)
      (cfg (some .seed) v r C false 0 0 0)
      (cfg none none r C (LocalAddressChain.ownerFrom ⟨0,hK⟩ false) (L r) (L r*C) (r (Nidx hK)*C)) :=by
  have h0:=chain_run hK r C v
  have h1:=mul_run hK r C true 0 0 rfl none
  have h2:=mul_run hK r C false (L r*C) 0 rfl none
  have h3:TM2.step (machine hK) (cfg (some .done) none r C (LocalAddressChain.ownerFrom ⟨0,hK⟩ false) (L r) (L r*C) (r (Nidx hK)*C))=some (cfg none none r C (LocalAddressChain.ownerFrom ⟨0,hK⟩ false) (L r) (L r*C) (r (Nidx hK)*C)):=rfl
  exact ticks_join (ticks_join (ticks_join h0 h1) h2) (ticks_one h3)
end SharpSparseBases.Algorithm.Binary.GridNumericProducts
