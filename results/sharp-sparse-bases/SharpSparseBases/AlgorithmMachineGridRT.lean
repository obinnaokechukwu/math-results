module
public import SharpSparseBases.AlgorithmMachineGridPowerZero
public import SharpSparseBases.AlgorithmMachineCompactCopy
public import SharpSparseBases.AlgorithmMachineUnaryBinary
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRT
open Turing ConditionalTM2 StackLinker CountedStackCompiler
inductive Bank | R | T | zero | copyWork | unary | binaryWork | power (k:FixedPower.Bank)
deriving DecidableEq,Fintype
inductive Phase | copy (isR isZero:Bool) (q:CompactCopy.Phase) | convert (isR:Bool) (q:UnaryBinary.Phase)
  | seed | power (q:FixedPower.Phase) | done
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def RT:Bank:=.power FixedPower.result
def factor:Bank:=.power (.inl .factor)
def word (isR:Bool):Bank:=if isR then RT else factor
def copySlot (isR isZero:Bool):CompactCopy.Bank→Bank
 | .source=>if isZero then .zero else if isR then .R else .T
 | .work=>.copyWork
 | .out=>if isZero then word isR else .unary
def copyLayout (isR isZero:Bool):Layout CompactCopy.Alphabet Alphabet:=⟨⟨copySlot isR isZero,by cases isR <;> cases isZero <;> intro i j h <;> cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def convertSlot (isR:Bool):UnaryBinary.Bank→Bank
 | .count=>.unary | .word=>word isR | .work=>.binaryWork
def convertLayout (isR:Bool):Layout UnaryBinary.Alphabet Alphabet:=⟨⟨convertSlot isR,by cases isR <;> intro i j h <;> cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def powerLayout:Layout FixedPower.Alphabet Alphabet:=⟨⟨Bank.power,fun _ _ h=>Bank.power.inj h⟩,fun _=>Equiv.refl Bool⟩
def afterCopy (isR isZero:Bool):Phase:=if isZero then .convert isR .next else .copy isR true .take
def afterConvert (isR:Bool):Phase:=if isR then .copy false false .take else .seed
def machine:Phase→Stmt
 | .copy r z q=>relocate (copyLayout r z) (.copy r z) (fun _=>afterCopy r z) (CompactCopy.machine q)
 | .convert r q=>relocate (convertLayout r) (.convert r) (fun _=>afterConvert r) (UnaryBinary.machine q)
 | .seed=>.push (.power FixedPower.count) (fun _=>false) (.goto fun _=>.power .initial)
 | .power q=>relocate powerLayout .power (fun _=>.done) (FixedPower.machine q)
 | .done=>.halt
def owners (R T zero unary result f exponent:List Bool):Bank→List Bool
 | .R=>R | .T=>T | .zero=>zero | .unary=>unary
 | .power k=>FixedPower.owners [] f [] exponent result k
 | _=>[]
def cfg (p:Option Phase) (R T zero unary result f exponent:List Bool):Cfg:=⟨p,none,owners R T zero unary result f exponent⟩
def input (w R T:ℕ):Cfg:=cfg (some (.copy true false .take)) (List.replicate R false) (List.replicate T true) (bits w 0) [] [] [] []
def output (w R T:ℕ):Cfg:=cfg none (List.replicate R false) (List.replicate T true) (bits w 0) [] (bits w (R*T)) (bits w T) []
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy r z q=>rw [machine,relocate_calls];exact CompactCopy.stack_calls q
  | convert r q=>rw [machine,relocate_calls];exact (UnaryBinary.stack_calls q).trans (by decide)
  | power q=>rw [machine,relocate_calls];exact (FixedPower.stack_calls q).trans (by decide)
  | seed | done=>simp [machine,stackCalls]
theorem stage {K Λ:Type} [DecidableEq K]
    (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase) (next:Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Reg)
    (hcode:∀ q,machine (tag q)=relocate L tag (fun _=>next) (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) Λ Reg} {s:K→List Bool}
    {b:Cfg} {o:Bank→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,none,s⟩)
    (hb:Related L tag (fun _=>next) a b)
    (ho:project L o=s)
    (hf:∀ j,(∀ k,j≠L.slot k) → o j=b.stk j):
    Ticks (TM2.step machine) n b ⟨some next,none,o⟩:=by
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next L tag (fun _=>next) child machine hcode h hb
  have he:u=o:=by
    funext j;by_cases hj:∃ k,j=L.slot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun ho k
      rw [←h2] at h1
      have hh:=congrArg (List.map (L.symbols k)) h1
      simpa [project,List.map_map,Function.comp_def] using hh
    · rw [huf j (fun k e=>hj ⟨k,e⟩),hf j (fun k e=>hj ⟨k,e⟩)]
  subst u;exact hu
set_option linter.unusedSimpArgs false in
theorem copy_count (isR:Bool) (R T zero x y:List Bool):
    let c:=if isR then R else T
    Ticks (TM2.step machine) (2*c.length+3)
      (cfg (some (.copy isR false .take)) R T zero [] x y [])
      (cfg (some (.copy isR true .take)) R T zero c x y []):=by
  intro c
  apply stage (copyLayout isR false) (Phase.copy isR false) (.copy isR true .take) CompactCopy.machine
      (fun _=>rfl) (CompactCopy.encoded_copy c [] none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases isR <;> cases k <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,c]
  · funext k;cases isR <;> cases k <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.owners,c]
  · intro j hj;cases j with
    | unary=>exact False.elim (hj .out (by cases isR <;> rfl))
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem copy_zero_R (R T zero c y:List Bool):
    Ticks (TM2.step machine) (2*zero.length+3)
      (cfg (some (.copy true true .take)) R T zero c [] y [])
      (cfg (some (.convert true .next)) R T zero c zero y []):=by
  apply stage (copyLayout true true) (Phase.copy true true) (.convert true .next) CompactCopy.machine
      (fun _=>rfl) (CompactCopy.encoded_copy zero [] none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,word,RT,FixedPower.result,FixedPower.owners]
  · funext k;cases k <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.owners,word,RT,FixedPower.result,FixedPower.owners]
  · intro j hj;cases j with
    | power k=>cases k with
      | inr b=>cases b with
        | false=>rfl
        | true=>exact False.elim (hj .out rfl)
      | inl k=>cases k <;> rfl
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem copy_zero_T (R T zero c x:List Bool):
    Ticks (TM2.step machine) (2*zero.length+3)
      (cfg (some (.copy false true .take)) R T zero c x [] [])
      (cfg (some (.convert false .next)) R T zero c x zero []):=by
  apply stage (copyLayout false true) (Phase.copy false true) (.convert false .next) CompactCopy.machine
      (fun _=>rfl) (CompactCopy.encoded_copy zero [] none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,word,factor,FixedPower.owners]
  · funext k;cases k <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.owners,word,factor,FixedPower.owners]
  · intro j hj;cases j with
    | power k=>cases k with
      | inr b=>cases b <;> rfl
      | inl k=>cases k with
        | factor=>exact False.elim (hj .out rfl)
        | _=>rfl
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem convert_R (w:ℕ) (R T c y:List Bool) (h:c.length<2^w):
    Ticks (TM2.step machine) (c.length*(2*w+3)+2)
      (cfg (some (.convert true .next)) R T (bits w 0) c (bits w 0) y [])
      (cfg (some (.copy false false .take)) R T (bits w 0) [] (bits w c.length) y []):=by
  have h0:=UnaryBinary.convert_run w 0 c none (by simpa using h)
  simp only [Nat.zero_add] at h0
  apply stage (convertLayout true) (Phase.convert true) (.copy false false .take) UnaryBinary.machine (fun _=>rfl) h0
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,convertLayout,convertSlot,cfg,owners,UnaryBinary.cfg,UnaryBinary.owners,word,RT,FixedPower.result,FixedPower.owners]
  · funext k;cases k <;> simp [project,convertLayout,convertSlot,cfg,owners,UnaryBinary.owners,word,RT,FixedPower.result,FixedPower.owners]
  · intro j hj;cases j with
    | unary=>exact False.elim (hj .count rfl)
    | power k=>cases k with
      | inr b=>cases b with
        | false=>rfl
        | true=>exact False.elim (hj .word rfl)
      | inl k=>cases k <;> rfl
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem convert_T (w:ℕ) (R T c x:List Bool) (h:c.length<2^w):
    Ticks (TM2.step machine) (c.length*(2*w+3)+2)
      (cfg (some (.convert false .next)) R T (bits w 0) c x (bits w 0) [])
      (cfg (some .seed) R T (bits w 0) [] x (bits w c.length) []):=by
  have h0:=UnaryBinary.convert_run w 0 c none (by simpa using h)
  simp only [Nat.zero_add] at h0
  apply stage (convertLayout false) (Phase.convert false) .seed UnaryBinary.machine (fun _=>rfl) h0
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,convertLayout,convertSlot,cfg,owners,UnaryBinary.cfg,UnaryBinary.owners,word,factor,FixedPower.owners]
  · funext k;cases k <;> simp [project,convertLayout,convertSlot,cfg,owners,UnaryBinary.owners,word,factor,FixedPower.owners]
  · intro j hj;cases j with
    | unary=>exact False.elim (hj .count rfl)
    | power k=>cases k with
      | inr b=>cases b <;> rfl
      | inl k=>cases k with
        | factor=>exact False.elim (hj .word rfl)
        | _=>rfl
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem seed_run (R T zero x y:List Bool):
    Ticks (TM2.step machine) 1
      (cfg (some .seed) R T zero [] x y [])
      (cfg (some (.power .initial)) R T zero [] x y [false]):=by
  apply ticks_one
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,FixedPower.owners,FixedPower.count,Function.update]
  funext k
  cases k with
  | power k=>cases k with
    | inl k=>cases k <;> rfl
    | inr b=>cases b <;> rfl
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem power_run (w x y:ℕ) (R T:List Bool) (n:ℕ)
    (h:Ticks (TM2.step FixedPower.machine) n (FixedPower.input w x y 1) (FixedPower.output w (x*y) y)):
    Ticks (TM2.step machine) n
      (cfg (some (.power .initial)) R T (bits w 0) [] (bits w x) (bits w y) [false])
      (cfg (some .done) R T (bits w 0) [] (bits w (x*y)) (bits w y) []):=by
  apply stage powerLayout Phase.power .done FixedPower.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k
    change (_ : List Bool).map id=_
    simp [cfg,owners,powerLayout,FixedPower.input,FixedPower.cfg];rfl
  · funext k
    change (_ : List Bool).map id=_
    simp [cfg,owners,powerLayout,FixedPower.output,FixedPower.cfg];rfl
  · intro j hj;cases j with
    | power k=>exact False.elim (hj k rfl)
    | _=>rfl
def price (w R T:ℕ):ℕ:=2*R+3+2*w+3+R*(2*w+3)+2+2*T+3+2*w+3+T*(2*w+3)+2+1+FixedPower.clock w 1+1
theorem encoded (w R T:ℕ) (hR:R<2^w) (hT:T<2^w) (hRT:R*T<2^w):
    ∃ n≤price w R T,Ticks (TM2.step machine) n (input w R T) (output w R T):=by
  let r:=List.replicate R false
  let t:=List.replicate T true
  let z:=bits w 0
  have hr:r.length<2^w:=by simpa [r] using hR
  have ht:t.length<2^w:=by simpa [t] using hT
  have h1:=copy_count true r t z [] []
  have h2:=copy_zero_R r t z r []
  have h3:=convert_R w r t r [] hr
  have h4:=copy_count false r t z (bits w R) []
  have h5:=copy_zero_T r t z t (bits w R)
  have h6:=convert_T w r t t (bits w R) ht
  have h7:=seed_run r t z (bits w R) (bits w T)
  obtain ⟨n,hn,hpow⟩:=FixedPower.encoded_power_general w R T 1 hT (by
    intro j hj
    have h:j=0 ∨ j=1:=by omega
    rcases h with rfl|rfl
    · simpa using hR
    · simpa using hRT)
  rw [pow_one] at hpow
  have h8:=power_run w R T r t n hpow
  have h9:TM2.step machine (cfg (some .done) r t z [] (bits w (R*T)) (bits w T) [])=some (output w R T):=rfl
  simp [r,t] at h1 h3 h4 h6
  refine ⟨_,?_,ticks_join h1 (ticks_join h2 (ticks_join h3 (ticks_join h4 (ticks_join h5 (ticks_join h6 (ticks_join h7 (ticks_join h8 (ticks_one h9))))))))⟩
  simp [z,bits_length,price];omega
end SharpSparseBases.Algorithm.Binary.GridRT
