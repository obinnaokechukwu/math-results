module
public import SharpSparseBases.AlgorithmMachineAuxiliaryCostWire
public import SharpSparseBases.AlgorithmMachineRawSeedWords
public import SharpSparseBases.AlgorithmMachineCopyWord
import Mathlib.Tactic

/-! Exact initial auxiliary cost state from physical W and unary axes.
The unit row word, common denominator D=1 (reverse word ABI), both
zero accumulators and repeated per-label cost wire are constructed by
real scans/copies. This is not a prefilled TrialEvaluate static state. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryCostState
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
inductive Bank (h:ℕ) | axis (i:Fin h) | weight | unit | D | zeroNum | zeroCount | weights |
  seedSaved | copySaved | copyRev | copySpare | cost (k:AuxiliaryCostWire.Bank h)
deriving DecidableEq,Repr,Fintype
inductive Phase (h:ℕ) | seed (q:RawSeedWords.Phase) | copyD (q:CopyWord.Phase) |
  copyZero (q:CopyWord.Phase) | cost (q:AuxiliaryCostWire.Phase h) | done
deriving DecidableEq,Repr,Fintype
instance (h:ℕ):Inhabited (Phase h):=⟨.seed (.field (.read true))⟩
abbrev Alphabet (h:ℕ) (_:Bank h):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (h:ℕ):=TM2.Cfg (Alphabet h) (Phase h) Register
abbrev Stmt (h:ℕ):=TM2.Stmt (Alphabet h) (Phase h) Register
variable {h:ℕ}
def seedSlot:InitialMaskField.Bank→Bank h
  | .input=>.weight | .saved=>.seedSaved | .mask=>.zeroNum | .radix=>.unit
def dSlot:CopyWord.Bank→Bank h
  | .source=>.unit | .saved=>.copySaved | .reverseCopy=>.D | .forwardCopy=>.copySpare
def zeroSlot:CopyWord.Bank→Bank h
  | .source=>.zeroNum | .saved=>.copySaved | .reverseCopy=>.copyRev | .forwardCopy=>.zeroCount
def costSlot:AuxiliaryCostWire.Bank h→Bank h
  | .axis i=>.axis i | .unit=>.unit | .weight=>.weight | .out=>.weights | k=>.cost k
def seedLayout (h:ℕ):Layout InitialMaskField.Alphabet (Alphabet h):=
  ⟨⟨seedSlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def dLayout (h:ℕ):Layout CopyWord.Alphabet (Alphabet h):=
  ⟨⟨dSlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def zeroLayout (h:ℕ):Layout CopyWord.Alphabet (Alphabet h):=
  ⟨⟨zeroSlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def costBack:Bank h→AuxiliaryCostWire.Bank h
  | .axis i=>.axis i | .unit=>.unit | .weight=>.weight | .weights=>.out | .cost k=>k | _=>.out
theorem cost_inverse:Function.LeftInverse (costBack (h:=h)) costSlot:=by intro k;cases k <;> rfl
def costLayout (h:ℕ):Layout (AuxiliaryCostWire.Alphabet h) (Alphabet h):=
  ⟨⟨costSlot,cost_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def machine :Phase h→Stmt h
  | .seed q=>relocate (seedLayout h) Phase.seed (fun _=>.copyD (.read true)) (RawSeedWords.machine q)
  | .copyD q=>relocate (dLayout h) Phase.copyD (fun _=>.copyZero (.read false)) (CopyWord.machine q)
  | .copyZero q=>relocate (zeroLayout h) Phase.copyZero (fun _=>.cost (AuxiliaryCostWire.phaseAt h h)) (CopyWord.machine q)
  | .cost q=>relocate (costLayout h) Phase.cost (fun _=>.done) (AuxiliaryCostWire.machine q)
  | .done=>.halt
def owners (sizes:Fin h→ℕ) (weight unit zeroNum D zeroCount weights:List Bool):Bank h→List Bool
  | .axis i=>List.replicate (sizes i) true | .weight=>weight | .unit=>unit | .zeroNum=>zeroNum
  | .D=>D | .zeroCount=>zeroCount | .weights=>weights | _=>[]
def cfg (p:Option (Phase h)) (sizes:Fin h→ℕ) (weight unit zeroNum D zeroCount weights:List Bool):Cfg h:=
  ⟨p,none,owners sizes weight unit zeroNum D zeroCount weights⟩

theorem liftExact {K P:Type} [DecidableEq K] (e:Layout (fun _:K=>Bool) (Alphabet h)) (tag:P→Phase h) (finish:Register→Phase h)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register) (hcode:∀q,machine (tag q)=relocate e tag finish (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) P Register} {r:Register} {u:K→List Bool}
    (run:Ticks (TM2.step child) n a ⟨none,r,u⟩)
    {s t:Bank h→List Bool} {q:P} (hs:Related e tag finish a ⟨some (tag q),a.var,s⟩)
    (hp:project e t=u) (hf:∀ j,(∀ k,j≠e.slot k)→t j=s j):
    Ticks (TM2.step machine) n ⟨some (tag q),a.var,s⟩ ⟨some (finish r),r,t⟩ := by
  obtain ⟨v,hv,hproj,hframe⟩:=halt_to_next e tag finish child machine hcode run hs
  have he:v=t:=by
    funext j
    by_cases hslot:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hslot
      have hh:List.map (e.symbols k).symm (v (e.slot k))=List.map (e.symbols k).symm (t (e.slot k)):=
        (congrFun hproj k).trans (congrFun hp k).symm
      have hm:=congrArg (List.map (e.symbols k)) hh
      simpa [List.map_map,Function.comp_def] using hm
    · have hn:∀k,j≠e.slot k:=fun k hk=>hslot ⟨k,hk⟩
      exact (hframe j hn).trans (hf j hn).symm
  rw [he] at hv
  exact hv

theorem seedRun (sizes:Fin h→ℕ) (w W:ℕ) (hw:0<w):
    Ticks (TM2.step machine) (2*w+5)
      (cfg (some (.seed (.field (.read true)))) sizes (bits w W) [] [] [] [] [])
      (cfg (some (.copyD (.read true))) sizes (bits w W) (bits w 1) (bits w 0) [] [] []):=by
  apply liftExact (seedLayout h) Phase.seed (fun _=>.copyD (.read true)) RawSeedWords.machine (fun _=>rfl)
    (RawSeedWords.encoded_binary w W hw)
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with
    | unit=>exact False.elim (hj .radix rfl)
    | zeroNum=>exact False.elim (hj .mask rfl)
    | _=>rfl

theorem dRun (sizes:Fin h→ℕ) (w W:ℕ):
    Ticks (TM2.step machine) (2*w+3)
      (cfg (some (.copyD (.read true))) sizes (bits w W) (bits w 1) (bits w 0) [] [] [])
      (cfg (some (.copyZero (.read false))) sizes (bits w W) (bits w 1) (bits w 0) (bits w 1).reverse [] []):=by
  have hr:=CopyWord.encoded_reverse_copy (bits w 1) none
  rw [bits_length] at hr
  apply liftExact (dLayout h) Phase.copyD (fun _=>.copyZero (.read false)) CopyWord.machine (fun _=>rfl) hr
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with
    | D=>exact False.elim (hj .reverseCopy rfl)
    | _=>rfl

theorem zeroRun (sizes:Fin h→ℕ) (w W:ℕ):
    Ticks (TM2.step machine) (3*w+4)
      (cfg (some (.copyZero (.read false))) sizes (bits w W) (bits w 1) (bits w 0) (bits w 1).reverse [] [])
      (cfg (some (.cost (AuxiliaryCostWire.phaseAt h h))) sizes (bits w W) (bits w 1) (bits w 0) (bits w 1).reverse (bits w 0) []):=by
  have hr:=CopyWord.encoded_forward_copy (bits w 0) none
  rw [bits_length] at hr
  apply liftExact (zeroLayout h) Phase.copyZero (fun _=>.cost (AuxiliaryCostWire.phaseAt h h)) CopyWord.machine (fun _=>rfl) hr
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with
    | zeroCount=>exact False.elim (hj .forwardCopy rfl)
    | _=>rfl

theorem weightRun (sizes:Fin h→ℕ) (w W:ℕ):
    Ticks (TM2.step machine) (AuxiliaryCostWire.price sizes (bits w 1) (bits w W))
      (cfg (some (.cost (AuxiliaryCostWire.phaseAt h h))) sizes (bits w W) (bits w 1) (bits w 0) (bits w 1).reverse (bits w 0) [])
      (cfg (some .done) sizes (bits w W) (bits w 1) (bits w 0) (bits w 1).reverse (bits w 0)
        (WeightScan.rawWeights w (AuxiliaryCostWire.costs sizes W))):=by
  apply liftExact (costLayout h) Phase.cost (fun _=>.done) AuxiliaryCostWire.machine (fun _=>rfl)
    (AuxiliaryCostWire.encoded_bits sizes w W)
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with
    | weights=>exact False.elim (hj .out rfl)
    | _=>rfl

def input (sizes:Fin h→ℕ) (w W:ℕ):Cfg h:=cfg (some (.seed (.field (.read true)))) sizes (bits w W) [] [] [] [] []
def output (sizes:Fin h→ℕ) (w W:ℕ):Cfg h:=cfg none sizes (bits w W) (bits w 1) (bits w 0) (bits w 1).reverse (bits w 0)
  (WeightScan.rawWeights w (AuxiliaryCostWire.costs sizes W))
def price (sizes:Fin h→ℕ) (w W:ℕ):ℕ:=(2*w+5)+(2*w+3)+(3*w+4)+AuxiliaryCostWire.price sizes (bits w 1) (bits w W)+1

theorem encoded (sizes:Fin h→ℕ) (w W:ℕ) (hw:0<w):
    Ticks (TM2.step machine) (price sizes w W) (input sizes w W) (output sizes w W):=by
  have h1:=seedRun sizes w W hw
  have h2:=dRun sizes w W
  have h3:=zeroRun sizes w W
  have h4:=weightRun sizes w W
  have h5:Ticks (TM2.step machine) 1 (cfg (some .done) sizes (bits w W) (bits w 1) (bits w 0) (bits w 1).reverse (bits w 0)
      (WeightScan.rawWeights w (AuxiliaryCostWire.costs sizes W))) (output sizes w W):=ticks_one rfl
  exact ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5

theorem price_eq (sizes:Fin h→ℕ) (w W:ℕ):price sizes w W=
    (2*w+5)+(2*w+3)+(3*w+4)+(List.ofFn sizes).sum*(6*w+11)+3*h+2:=by
  unfold price
  rw [AuxiliaryCostWire.price_bits]
  omega
theorem stack_calls (p:Phase h):stackCalls (machine p)≤4:=by
  cases p with
  | seed q=>
    rw [machine,relocate_calls]
    cases q with
    | field q=>rw [RawSeedWords.machine,relocate_calls];exact InitialMaskField.stack_calls false q
    | one=>decide
    | done=>decide
  | copyD q=>rw [machine,relocate_calls];exact (CopyWord.stack_calls q).trans (by decide)
  | copyZero q=>rw [machine,relocate_calls];exact (CopyWord.stack_calls q).trans (by decide)
  | cost q=>rw [machine,relocate_calls];exact (AuxiliaryCostWire.stack_calls q).trans (by decide)
  | done=>simp [machine,stackCalls]
def size (sizes:Fin h→ℕ) (w:ℕ):ℕ:=(List.ofFn sizes).sum+w
theorem input_bound (sizes:Fin h→ℕ) (w W:ℕ):Bounded (input sizes w W).stk (size sizes w):=by
  intro k
  cases k with
  | axis i=>
    have hi:sizes i∈List.ofFn sizes:=List.mem_ofFn.mpr ⟨i,rfl⟩
    have hq:=List.le_sum_of_mem hi
    simp [input,cfg,owners,size]
    omega
  | _=>simp [input,cfg,owners,size,bits_length]
private theorem stmt_support (q:Stmt h):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (h:ℕ):∃ S,TM1.Supports (tr (@machine h)) S:=by
  have H:TM2.Supports (@machine h) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ H⟩
def polyPrice (h S:ℕ):ℕ:=(2*S+5)+(2*S+3)+(3*S+4)+S*(6*S+11)+3*h+2
theorem price_bound (sizes:Fin h→ℕ) (w W:ℕ):price sizes w W≤polyPrice h (size sizes w):=by
  rw [price_eq]
  unfold polyPrice size
  gcongr <;> omega
def ordinaryClock (h S:ℕ):ℕ:=let n:=polyPrice h S;n*(1+4*(2*(S+4*n)+3))
theorem encoded_one_tape (sizes:Fin h→ℕ) (w W:ℕ) (hw:0<w):
    ∃ z:TapeCfg (Alphabet h) (Phase h) Register,∃ t≤ordinaryClock h (size sizes w),
      TrCfg (output sizes w W) z ∧ Ticks (TM1.step (tr machine)) t (packedTape (size sizes w) (input sizes w W)) z:=by
  have hb:=input_bound sizes w W
  have hp:=price_bound sizes w W
  obtain ⟨z,t,ht,hrel,hRun⟩:=translate_run machine (encoded sizes w W hw) (packedTape_related _ _ hb) _ 4 hb stack_calls
  exact ⟨z,t,ht.trans (by unfold ordinaryClock;exact Nat.mul_le_mul hp (by omega)),hrel,hRun⟩
end SharpSparseBases.Algorithm.Binary.AuxiliaryCostState
