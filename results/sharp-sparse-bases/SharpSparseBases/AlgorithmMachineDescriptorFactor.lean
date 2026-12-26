module
public import SharpSparseBases.AlgorithmMachineDescriptorMask
public import SharpSparseBases.AlgorithmMachineTokenTagStream

/-! Actual descriptor factor controller: raw prefix and unary remaining
support count produce the support cursor; shared dense source tables
produce four row masks; the two physical outputs feed actual token
lookup, then the tag stream feeds the literal compact factor generator.
No descriptor mask, expanded token list or tag stream is supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFactor
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank | raw (k : RawTokenStream.Bank) | desc (k : DescriptorMask.Bank)
 | tag (k : TokenTagStream.Bank) | factor (k : WeightedFactors.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | raw (p : RawTokenStream.Phase) | desc (p : DescriptorMask.Phase)
 | tag (p : TokenTagStream.Phase) | factor (p : WeightedFactors.Phase) | done
deriving DecidableEq
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def rawSlot : RawTokenStream.Bank→Bank | .out=>.tag .stream | k=>.raw k
def descSlot : DescriptorMask.Bank→Bank | .mask i=>.tag (.rows i) | k=>.desc k
def tagSlot : TokenTagStream.Bank→Bank | .out=>.factor .source | k=>.tag k
def rawLayout : Layout RawTokenStream.Alphabet Alphabet:=⟨⟨rawSlot,by intro a b h;cases a <;> cases b <;> simp_all [rawSlot]⟩,fun _=>Equiv.refl Bool⟩
def descLayout : Layout DescriptorMask.Alphabet Alphabet:=⟨⟨descSlot,by intro a b h;cases a <;> cases b <;> simp_all [descSlot]⟩,fun _=>Equiv.refl Bool⟩
def tagLayout : Layout TokenTagStream.Alphabet Alphabet:=⟨⟨tagSlot,by intro a b h;cases a <;> cases b <;> simp_all [tagSlot]⟩,fun _=>Equiv.refl Bool⟩
def factorLayout : Layout WeightedFactors.Alphabet Alphabet:=⟨⟨Bank.factor,fun _ _ h=>Bank.factor.inj h⟩,fun _=>Equiv.refl Bool⟩
def maskMode : TokenTagStream.Mode→DescriptorMask.Mode | .paired=>.paired | _=>.plain
def machine (m : TokenTagStream.Mode) : Phase→Stmt
 | .raw p=>relocate rawLayout Phase.raw (fun _=>.desc (DescriptorMask.start (maskMode m) 0)) (RawTokenStream.machine p)
 | .desc p=>relocate descLayout Phase.desc (fun _=>.tag .support) (DescriptorMask.machine p)
 | .tag p=>relocate tagLayout Phase.tag (fun _=>.factor .head) (TokenTagStream.machine m p)
 | .factor p=>relocate factorLayout Phase.factor (fun _=>.done) (WeightedFactors.machine p)
 | .done=>.halt
-- Every slot not shared at a handoff has its own physical owner.
def owners (raw : RawTokenStream.Bank→List Bool) (desc : DescriptorMask.Bank→List Bool)
    (tag : TokenTagStream.Bank→List Bool) (factor : WeightedFactors.Bank→List Bool) : Bank→List Bool
 | .raw .out | .desc (.mask _) | .tag .out=>[]
 | .raw k=>raw k | .desc k=>desc k | .tag k=>tag k | .factor k=>factor k

def tags {R C N : ℕ} (m : TokenTagStream.Mode) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (i j a d : ℕ) (pre : List ℕ) (l : ℕ):List (List WeightedTag.Tag):=
  TokenTagStream.tagsAt m 0 i j a d (fun k=>DescriptorMask.sourceRow (maskMode m) k I marks x y c) (RawTokenStream.supportLists pre N l)

def input {R C N : ℕ} (m : TokenTagStream.Mode) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (i j a d : ℕ) (pre : List ℕ) (l b w : ℕ):Cfg:=
  ⟨some (.raw .prefix),none,owners (RawTokenStream.input pre N l).stk
    (DescriptorMask.input (maskMode m) I marks x y c).stk
    (TokenTagStream.owners [] [] [] i j a d (fun _=>[]) [] [] [])
    (WeightedFactor.owners (bits b 0) (bits w 0) [] [] [] [false])⟩
def price {R C N : ℕ} (m : TokenTagStream.Mode) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (i j a d : ℕ) (pre : List ℕ) (l b w : ℕ):ℕ:=
  RawTokenStream.totalPrice pre N l+DescriptorMask.totalPrice (N:=N) (maskMode m) x y c+
  TokenTagStream.price m i j a d (fun k=>DescriptorMask.sourceRow (maskMode m) k I marks x y c) (RawTokenStream.supportLists pre N l)+
    WeightedFactors.loopPrice b w (tags m I marks x y c i j a d pre l)+2

theorem stack_calls (m : TokenTagStream.Mode) (p : Phase):stackCalls (machine m p)≤6:=by
  cases p with
  | raw p=>rw [machine,relocate_calls];exact (RawTokenStream.stack_calls p).trans (by decide)
  | desc p=>rw [machine,relocate_calls];exact (DescriptorMask.stack_calls p).trans (by decide)
  | tag p=>rw [machine,relocate_calls];exact TokenTagStream.stack_calls m p
  | factor p=>rw [machine,relocate_calls];exact (WeightedFactors.stack_calls p).trans (by decide)
  | done=>simp [machine,stackCalls]
set_option linter.unusedSimpArgs false in
theorem encoded {R C N : ℕ} (m : TokenTagStream.Mode) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (i j a d : ℕ) (pre : List ℕ) (l b w : ℕ)
    (hpre:∀ z∈pre,z<N) (hb:0<b) (hw:0<w):
    ∃ n≤price m I marks x y c i j a d pre l b w,∃ out:Cfg,
      Ticks (TM2.step (machine m)) n (input m I marks x y c i j a d pre l b w) out ∧ out.l=none ∧ out.var=none ∧
      out.stk (.raw .prefix)=RawTokenStream.prefixWire pre ∧
      out.stk (.desc .tableI)=DenseRowRead.dense I ∧ out.stk (.desc .tableM)=DenseRowRead.markedDense I marks ∧
      project factorLayout out.stk=(WeightedFactors.output b w (tags m I marks x y c i j a d pre l)).stk := by
  let X:=input m I marks x y c i j a d pre l b w
  let rows:=fun k=>DescriptorMask.sourceRow (maskMode m) k I marks x y c
  let ss:=RawTokenStream.supportLists pre N l
  let T:=tags m I marks x y c i j a d pre l
  have h0:=RawTokenStream.encoded_stream pre N l
  have hr0:Related rawLayout Phase.raw (fun _=>.desc (DescriptorMask.start (maskMode m) 0)) (RawTokenStream.input pre N l) X:=by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,rawLayout,rawSlot,X,input,owners,RawTokenStream.input,RawTokenStream.cfg,RawTokenStream.owners,TokenTagStream.owners]
  obtain ⟨s0,hs0,hv0,hf0⟩:=halt_to_next rawLayout Phase.raw (fun _=>.desc (DescriptorMask.start (maskMode m) 0))
    RawTokenStream.machine (machine m) (fun _=>rfl) h0 hr0
  have g0 (k:RawTokenStream.Bank):s0 (rawSlot k)=(RawTokenStream.output pre N l).stk k:=by
    have h:=congrFun hv0 k;change (s0 (rawSlot k)).map id=_ at h;rw [List.map_id] at h;exact h
  have hd:=DescriptorMask.encoded (maskMode m) I marks x y c
  have hr1:Related descLayout Phase.desc (fun _=>.tag .support) (DescriptorMask.input (maskMode m) I marks x y c)
      ⟨some (.desc (DescriptorMask.start (maskMode m) 0)),none,s0⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k
    have h:=hf0 (descSlot k) (by intro z;cases z <;> cases k <;> simp [rawLayout,rawSlot,descSlot])
    simp [project,descLayout,h,X,input,owners,DescriptorMask.input,DescriptorMask.cfg,DescriptorMask.owners,TokenTagStream.owners]
    cases k <;> rfl
  obtain ⟨s1,hs1,hv1,hf1⟩:=halt_to_next descLayout Phase.desc (fun _=>.tag .support)
    DescriptorMask.machine (machine m) (fun _=>rfl) hd hr1
  change ∀ j,(∀ k,j≠descLayout.slot k)→s1 j=s0 j at hf1
  have g1 (k:DescriptorMask.Bank):s1 (descSlot k)=(DescriptorMask.output (maskMode m) I marks x y c).stk k:=by
    have h:=congrFun hv1 k;change (s1 (descSlot k)).map id=_ at h;rw [List.map_id] at h;exact h
  have hbound:∀ cs∈ss,∀ z∈cs,∀ k,z<(rows k).length:=by
    intro cs hcs z hz k
    have hN:(rows k).length=N:=by simp [rows,DescriptorMask.sourceRow,DenseRowRead.row_length]
    rw [hN]
    simp [ss,RawTokenStream.supportLists] at hcs
    rcases hcs with hcs|hcs
    · obtain ⟨v,hv,rfl⟩:=hcs;have h : z=v:=by simpa using hz
      simpa [h] using hpre v hv
    · obtain ⟨_,rfl⟩:=hcs;exact List.mem_range.mp hz
  obtain ⟨nt,hnt,ht⟩:=TokenTagStream.encoded m i j a d rows ss hbound
  have hr2:Related tagLayout Phase.tag (fun _=>.factor .head) (TokenTagStream.input m i j a d rows ss)
      ⟨some (.tag .support),none,s1⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (s1 (tagSlot k)).map id = _;rw [List.map_id]
    cases k with
    | stream=>
      have h:=hf1 (.tag .stream) (by intro z;cases z <;> simp [descLayout,descSlot])
      simp only [tagSlot];rw [h]
      exact g0 .out
    | rows k=>exact g1 (.mask k)
    | force k=>
      have h:=hf1 (.tag (.force k)) (by intro z;cases z <;> simp [descLayout,descSlot])
      have h':=hf0 (.tag (.force k)) (by intro z;cases z <;> simp [rawLayout,rawSlot])
      simp [tagSlot,h,h',X,input,owners,TokenTagStream.input,TokenTagStream.cfg,TokenTagStream.owners]
    | tag k=>
      have h:=hf1 (.tag (.tag k)) (by intro z;cases z <;> simp [descLayout,descSlot])
      have h':=hf0 (.tag (.tag k)) (by intro z;cases z <;> simp [rawLayout,rawSlot])
      simp [tagSlot,h,h',X,input,owners,TokenTagStream.input,TokenTagStream.cfg,TokenTagStream.owners]
    | pos | col | rev=>
      simp only [tagSlot]
      rw [hf1 _ (by intro z;cases z <;> simp [descLayout,descSlot]),hf0 _ (by intro z;cases z <;> simp [rawLayout,rawSlot])]
      rfl
    | out=>
      simp only [tagSlot];rw [hf1 _ (by intro z;cases z <;> simp [descLayout,descSlot]),hf0 _ (by intro z;cases z <;> simp [rawLayout,rawSlot])]
      rfl
  obtain ⟨s2,hs2,hv2,hf2⟩:=halt_to_next tagLayout Phase.tag (fun _=>.factor .head)
    (TokenTagStream.machine m) (machine m) (fun _=>rfl) ht hr2
  change ∀ j,(∀ k,j≠tagLayout.slot k)→s2 j=s1 j at hf2
  have g2 (k:TokenTagStream.Bank):s2 (tagSlot k)=(TokenTagStream.output m i j a d rows ss).stk k:=by
    have h:=congrFun hv2 k;change (s2 (tagSlot k)).map id=_ at h;rw [List.map_id] at h;exact h
  obtain ⟨nf,hnf,hf⟩:=WeightedFactors.encoded_factors b w T hb hw
  have hr3:Related factorLayout Phase.factor (fun _=>.done) (WeightedFactors.input b w T)
      ⟨some (.factor .head),none,s2⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (s2 (.factor k)).map id=_;rw [List.map_id]
    cases k with
    | source=>exact g2 .out
    | mono k | work | out=>
      rw [hf2 _ (by intro z;cases z <;> simp [tagLayout,tagSlot]),hf1 _ (by intro z;cases z <;> simp [descLayout,descSlot]),hf0 _ (by intro z;cases z <;> simp [rawLayout,rawSlot])]
      rfl
  obtain ⟨s3,hs3,hv3,hf3⟩:=halt_to_next factorLayout Phase.factor (fun _=>.done)
    WeightedFactors.machine (machine m) (fun _=>rfl) hf hr3
  change ∀ j,(∀ k,j≠factorLayout.slot k)→s3 j=s2 j at hf3
  let out:Cfg:=⟨none,none,s3⟩
  have he:TM2.step (machine m) ⟨some .done,none,s3⟩=some out:=rfl
  refine ⟨RawTokenStream.totalPrice pre N l+DescriptorMask.totalPrice (N:=N) (maskMode m) x y c+nt+nf+1,?_,out,
    ticks_join (ticks_join (ticks_join (ticks_join hs0 hs1) hs2) hs3) (ticks_one he),rfl,rfl,?_,?_,?_,hv3⟩
  · change _≤RawTokenStream.totalPrice pre N l+DescriptorMask.totalPrice (N:=N) (maskMode m) x y c+TokenTagStream.price m i j a d rows ss+WeightedFactors.loopPrice b w T+2
    omega
  · change s3 (.raw .prefix)=_
    rw [hf3 _ (by intro z;cases z <;> simp [factorLayout]),hf2 _ (by intro z;cases z <;> simp [tagLayout,tagSlot]),hf1 _ (by intro z;cases z <;> simp [descLayout,descSlot])]
    exact g0 .prefix
  · change s3 (.desc .tableI)=_
    rw [hf3 _ (by intro z;cases z <;> simp [factorLayout]),hf2 _ (by intro z;cases z <;> simp [tagLayout,tagSlot])]
    exact g1 .tableI
  · change s3 (.desc .tableM)=_
    rw [hf3 _ (by intro z;cases z <;> simp [factorLayout]),hf2 _ (by intro z;cases z <;> simp [tagLayout,tagSlot])]
    exact g1 .tableM
end SharpSparseBases.Algorithm.Binary.DescriptorFactor
