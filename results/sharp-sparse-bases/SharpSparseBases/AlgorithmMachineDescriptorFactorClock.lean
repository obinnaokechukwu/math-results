module
public import SharpSparseBases.AlgorithmMachineDescriptorFactorSource
public import SharpSparseBases.AlgorithmMachineRawTokenClock
public import SharpSparseBases.AlgorithmMachineWeightedFactorsClock

/-! A polynomial bound in the actual dense-table and unary input
lengths, followed by the genuine ordinary one-tape compiler. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFactor
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker SharpSparseBases.Algorithm
open CountedTapeShuttle (TapeCfg)
instance : Inhabited Phase:=⟨.done⟩
deriving instance Fintype for Phase
private theorem supports_stmt (s:Stmt):TM2.SupportsStmt Finset.univ s:=by
  induction s with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (m : TokenTagStream.Mode):∃ S,TM1.Supports (tr (machine m)) S:=by
  have h:TM2.Supports (machine m) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>supports_stmt _⟩
  exact ⟨_,tr_supports (machine m) h⟩

def inputLen {R C N : ℕ} (I : Fin R→Finset (Fin N)) (marks : Fin R→Fin N→Finset (Fin C))
    (i j a d : ℕ) (pre : List ℕ) (l b w : ℕ):ℕ:=
  (RawTokenStream.prefixWire pre).length+l+R+C+N+i+j+a+d+b+w+(DenseRowRead.dense I).length+(DenseRowRead.markedDense I marks).length+1

set_option linter.unusedSimpArgs false in
theorem input_bound {R C N : ℕ} (m : TokenTagStream.Mode) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (i j a d : ℕ) (pre : List ℕ) (l b w : ℕ):
    Bounded (input m I marks x y c i j a d pre l b w).stk (inputLen I marks i j a d pre l b w):=by
  intro k
  have hx:=x.isLt;have hy:=y.isLt;have hc:=c.isLt
  cases k with
  | raw k=>cases k <;> simp [input,owners,RawTokenStream.input,RawTokenStream.cfg,RawTokenStream.owners,RawTokenStream.tokens,RowLookup.tokens,inputLen] <;> omega
  | desc k=>cases k <;> simp [input,owners,DescriptorMask.input,DescriptorMask.cfg,DescriptorMask.owners,DescriptorMask.tokens,RowLookup.tokens,inputLen] <;> omega
  | tag k=>cases k with
    | force k=>cases k <;> simp [input,owners,TokenTagStream.owners,PairForce.owners,PairForce.tokens,RowLookup.tokens,inputLen] <;> omega
    | tag k=>cases k with
      | dense k=>cases k with
        | horner k=>cases k <;> simp [input,owners,TokenTagStream.owners,TokenTag.owners,RowLookup.tokens,inputLen,DenseRowRead.owners,LocalUnaryAddress.owners]
        | _=>simp [input,owners,TokenTagStream.owners,TokenTag.owners,RowLookup.tokens,inputLen,DenseRowRead.owners,LocalUnaryAddress.owners]
      | _=>simp [input,owners,TokenTagStream.owners,TokenTag.owners,RowLookup.tokens,inputLen]
    | _=>simp [input,owners,TokenTagStream.owners,inputLen]
  | factor k=>cases k with
    | mono k=>cases k <;> simp [input,owners,WeightedFactor.owners,TinyMono.owners,WeightedMonoEmit.owners,bits_length,inputLen] <;> omega
    | _=>simp [input,owners,WeightedFactor.owners,inputLen]

theorem tokenPrice_bound (L p y i j a d : ℕ) (hp:p≤L) (hy:y≤L) (hi:i≤L) (hj:j≤L) (ha:a≤L) (hd:d≤L) :
    TokenTagStream.tokenPrice p y i j a d≤200*(L+1) := by
  unfold TokenTagStream.tokenPrice TokenTagStream.forcePrice TokenTag.onePrice
  omega

theorem tokenListPrice_bound (L p i j a d : ℕ) (cs : List ℕ) (hp:p≤L) (hi:i≤L) (hj:j≤L) (ha:a≤L) (hd:d≤L)
    (hcs:∀ y∈cs,y≤L):TokenTagStream.tokenListPrice p i j a d cs≤cs.length*(200*(L+1)) := by
  induction cs with
  | nil=>simp [TokenTagStream.tokenListPrice]
  | cons y cs ih=>
    have h:=tokenPrice_bound L p y i j a d hp (hcs y (by simp)) hi hj ha hd
    have h' := ih (fun z hz=>hcs z (by simp [hz]))
    simp only [TokenTagStream.tokenListPrice,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

theorem supportPrice_bound (L p i j a d : ℕ) (ss : List (List ℕ)) (hp:p+ss.length≤L)
    (hi:i≤L) (hj:j≤L) (ha:a≤L) (hd:d≤L) (hs:∀ cs∈ss,cs.length≤L+1 ∧ ∀ y∈cs,y≤L):
    TokenTagStream.supportPrice p i j a d ss≤ss.length*(2+(L+1)*(200*(L+1))) := by
  induction ss generalizing p with
  | nil=>simp [TokenTagStream.supportPrice]
  | cons cs ss ih=>
    have hc:=hs cs (by simp)
    have h:=tokenListPrice_bound L p i j a d cs (by omega) hi hj ha hd hc.2
    have h' := ih (p+1) (by simp at hp;omega) (fun s hs'=>hs s (by simp [hs']))
    have hm:=Nat.mul_le_mul_right (200*(L+1)) hc.1
    simp only [TokenTagStream.supportPrice,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

theorem tag_wire_bound (L : ℕ) (m : TokenTagStream.Mode) (p i j a d : ℕ) (rows : Fin 4→List Bool) (ss : List (List ℕ))
    (hs:∀ cs∈ss,cs.length≤L+1): (WeightedFactors.wire (TokenTagStream.tagsAt m p i j a d rows ss)).length≤ss.length*(6*(L+1)+2)+1 := by
  induction ss generalizing p with
  | nil=>simp [TokenTagStream.tagsAt,WeightedFactors.wire]
  | cons cs ss ih=>
    have hc:=hs cs (by simp)
    have h:=ih (p+1) (fun s hs'=>hs s (by simp [hs']))
    have hlen:(WeightedFactors.wire (TokenTagStream.tagsAt m p i j a d rows (cs::ss))).length=
      6*cs.length+2+(WeightedFactors.wire (TokenTagStream.tagsAt m (p+1) i j a d rows ss)).length := by
      simp [TokenTagStream.tagsAt,WeightedFactors.wire,WeightedFactors.supportRecord,WeightedFactors.supportWire_length,List.flatMap_cons];omega
    rw [hlen]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem raw_supports_bound (L N l : ℕ) (pre : List ℕ) (hP:(RawTokenStream.prefixWire pre).length+l≤L) (hN:N≤L)
    (hp:∀ y∈pre,y<N):
    (RawTokenStream.supportLists pre N l).length≤L ∧
      ∀ cs∈RawTokenStream.supportLists pre N l,cs.length≤L+1 ∧ ∀ y∈cs,y≤L := by
  have hp' := RawTokenStream.pre_count_bound pre
  constructor
  · simp [RawTokenStream.supportLists];omega
  · intro cs hcs
    simp [RawTokenStream.supportLists] at hcs
    rcases hcs with hcs|hcs
    · obtain ⟨z,hz,rfl⟩:=hcs;simpa using (hp z hz).le.trans hN
    · obtain ⟨_,rfl⟩:=hcs
      refine ⟨by simpa using hN.trans (Nat.le_succ L),?_⟩
      intro y hy;exact (List.mem_range.mp hy).le.trans hN

def descBound (L : ℕ):ℕ:=4*(MarkedRowRead.price L L L L+MarkedRowRead.densePrice L L)+1

theorem desc_price_bound {R C N : ℕ} (L : ℕ) (m : TokenTagStream.Mode) (x y : Fin R) (c : Fin C)
    (hR:R≤L) (hC:C≤L) (hN:N≤L):DescriptorMask.totalPrice (N:=N) (maskMode m) x y c≤descBound L := by
  have hb (k:Fin 4):DescriptorMask.onePrice (N:=N) (maskMode m) k x y c≤MarkedRowRead.price L L L L+MarkedRowRead.densePrice L L:=by
    have hz:(DescriptorMask.rowIndex (maskMode m) k x y).val≤L:=(DescriptorMask.rowIndex (maskMode m) k x y).isLt.le.trans hR
    have hc:c.val≤L:=c.isLt.le.trans hC
    have h1:MarkedRowRead.price (DescriptorMask.rowIndex (maskMode m) k x y).val C c.val N≤MarkedRowRead.price L L L L:=by unfold MarkedRowRead.price MarkedRowRead.densePrice;gcongr
    have h2:MarkedRowRead.densePrice (DescriptorMask.rowIndex (maskMode m) k x y).val N≤MarkedRowRead.densePrice L L:=by unfold MarkedRowRead.densePrice;gcongr
    simp only [DescriptorMask.onePrice]
    split <;> omega
  unfold DescriptorMask.totalPrice descBound
  have h0:=hb 0;have h1:=hb 1;have h2:=hb 2;have h3:=hb 3
  omega

def wireBound (L : ℕ):ℕ:=L*(6*(L+1)+2)+1
def bound (L b w : ℕ):ℕ:=RawTokenStream.majorant L L L+descBound L+
  L*(2+(L+1)*(200*(L+1)))+wireBound L+3+wireBound L*(WeightedFactors.perToken b w+7)+2

theorem price_bound {R C N : ℕ} (m : TokenTagStream.Mode) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (i j a d : ℕ) (pre : List ℕ) (l b w : ℕ)
    (hp:∀ z∈pre,z<N):price m I marks x y c i j a d pre l b w≤bound (inputLen I marks i j a d pre l b w) b w := by
  let L:=inputLen I marks i j a d pre l b w
  let ss:=RawTokenStream.supportLists pre N l
  let rows:=fun k=>DescriptorMask.sourceRow (maskMode m) k I marks x y c
  let T:=tags m I marks x y c i j a d pre l
  have hR:R≤L:=by unfold L inputLen;omega
  have hC:C≤L:=by unfold L inputLen;omega
  have hN:N≤L:=by unfold L inputLen;omega
  have hP:(RawTokenStream.prefixWire pre).length+l≤L:=by unfold L inputLen;omega
  have hi:i≤L:=by unfold L inputLen;omega
  have hj:j≤L:=by unfold L inputLen;omega
  have ha:a≤L:=by unfold L inputLen;omega
  have hd:d≤L:=by unfold L inputLen;omega
  obtain ⟨hs,hs'⟩:=raw_supports_bound L N l pre hP hN hp
  change ss.length≤L at hs
  have hraw:=RawTokenStream.totalPrice_bound pre N l
  have hraw':RawTokenStream.majorant (RawTokenStream.prefixWire pre).length N l≤RawTokenStream.majorant L L L:=by unfold RawTokenStream.majorant;gcongr <;> omega
  have desc:=desc_price_bound L m x y c hR hC hN
  have ht:=supportPrice_bound L 0 i j a d ss (by simpa using hs) hi hj ha hd hs'
  have ht':ss.length*(2+(L+1)*(200*(L+1)))≤L*(2+(L+1)*(200*(L+1))):=Nat.mul_le_mul_right _ hs
  have hwire:=tag_wire_bound L m 0 i j a d rows ss (fun cs hc=>(hs' cs hc).1)
  have hwire':(WeightedFactors.wire T).length≤wireBound L:=by
    have hmul:=Nat.mul_le_mul_right (6*(L+1)+2) hs
    change (WeightedFactors.wire T).length≤_ at hwire
    unfold wireBound;omega
  have hf:=WeightedFactors.loop_price_bound b w T
  have hf':=(Nat.mul_le_mul_right (WeightedFactors.perToken b w+7) hwire')
  change RawTokenStream.totalPrice pre N l+DescriptorMask.totalPrice (N:=N) (maskMode m) x y c+TokenTagStream.price m i j a d rows ss+WeightedFactors.loopPrice b w T+2≤bound L b w
  unfold TokenTagStream.price bound
  change _+_+(TokenTagStream.supportPrice 0 i j a d ss+(WeightedFactors.wire T).length+3)+_+2≤_
  omega
def tapeClock (L b w : ℕ):ℕ:=let T:=bound L b w;T*(1+6*(2*(L+6*T)+3))

theorem encoded_source_one_tape {R C N B : ℕ} (m : TokenTagStream.Mode) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (i j : Fin B) (a d : Fin N)
    (k : ℕ) (u : ℚ) (pre : List (ColumnToken B N)) (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (b w : ℕ) (hb:0<b) (hw:0<w):
    let ranks:=pre.map (fun t=>t.2.val)
    let l:=B-pre.length
    let L:=inputLen I marks i.val j.val a.val d.val ranks l b w
    let descr:WeightedTagSource.Descr B N:=⟨TokenTagStream.descriptorKind m I marks x y c i j a d,k,u⟩
    ∃ z:TapeCfg Alphabet Phase Reg,∃ n≤tapeClock L b w,∃ out:Cfg,
      TrCfg out z ∧ Ticks (TM1.step (tr (machine m))) n (packedTape L (input m I marks x y c i.val j.val a.val d.val ranks l b w)) z ∧
      out.l=none ∧ out.var=none ∧ out.stk (.raw .prefix)=RawTokenStream.prefixWire ranks ∧
      out.stk (.desc .tableI)=DenseRowRead.dense I ∧ out.stk (.desc .tableM)=DenseRowRead.markedDense I marks ∧
      out.stk (.factor .out)=CompactFactor.factorsWire b w (aggregate (sampleOf (WeightedTagSource.term descr).factors pre ((columnSupports B N).drop pre.length))).reverse := by
  intro ranks l L descr
  obtain ⟨n,hn,out,h,hl,hv,hpre,hI,hM,ho⟩:=encoded_source m I marks x y c i j a d k u pre hp b w hb hw
  have hB:=input_bound m I marks x y c i.val j.val a.val d.val ranks l b w
  obtain ⟨z,t,ht,hr,hT⟩:=translate_run (machine m) h (packedTape_related _ _ hB) _ 6 hB (stack_calls m)
  have hp':∀ v∈ranks,v<N:=by intro v hv;obtain ⟨t,_,rfl⟩:=List.mem_map.mp hv;exact t.2.isLt
  have hn':n≤bound L b w:=hn.trans (price_bound m I marks x y c i.val j.val a.val d.val ranks l b w hp')
  refine ⟨z,t,ht.trans ?_,out,hr,hT,hl,hv,hpre,hI,hM,ho⟩
  unfold tapeClock
  exact Nat.mul_le_mul hn' (by omega)
end SharpSparseBases.Algorithm.Binary.DescriptorFactor
