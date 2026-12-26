module
public import SharpSparseBases.AlgorithmMachineDescriptorRetireSource
public import SharpSparseBases.AlgorithmMachineFiniteFanout
public import SharpSparseBases.AlgorithmMachineOnesWireSource
import Mathlib.Tactic

/-! Exact fixed source context of the descriptor emitter. The same
physical N and width words are reused via paid fanout for every
child role, the dense original tables and prefix are aliased (not
duplicated), and each writer seed/shape/numerator/index is copied
from its distinct retained owner. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorContext
open Turing
open ConditionalTM2 (Ticks)
abbrev Bank:=DescriptorJob.Bank
abbrev K:=DescriptorRetire.K
abbrev Context:=Fin 20→List Bool
def writerRoute (i:Fin 12):Fin 20:=![14,13,11,13,0,15,16,13,12,17,18,19] i
def route:Bank→Fin 20
  | .core (.raw .slots)=>1
  | .core (.raw .alphabet)=>2
  | .core (.desc .N)=>2
  | .core (.desc .C)=>3
  | .core (.desc .x)=>4
  | .core (.desc .y)=>5
  | .core (.desc .c)=>6
  | .core (.tag (.force .i))=>7
  | .core (.tag (.force .j))=>8
  | .core (.tag (.force .a))=>9
  | .core (.tag (.force .d))=>10
  | .core (.factor (.mono .expTemplate))=>11
  | .core (.factor (.mono .coeffTemplate))=>12
  | .core (.factor .out)=>13
  | .core (.tag (.tag (.dense (.horner .radix))))=>13
  | .writer (some i)=>writerRoute i
  | _=>0
def context (paired:Bool) (l N C x y c i j a d k b w V n idx:ℕ):Context:=
  ![[],List.replicate l false,List.replicate N false,List.replicate C false,
    List.replicate x false,List.replicate y false,List.replicate c false,
    List.replicate i false,List.replicate j false,List.replicate a false,List.replicate d false,
    bits b 0,bits w 0,[false],OdometerInit.capsWire (DescriptorFields.shape paired k),[false,false],
    AddressPair.degreeSingle b (DescriptorFields.shape paired k),List.replicate (V-w) false,
    (bits V n).reverse,List.replicate idx false]
def paired (m:TokenTagStream.Mode):Bool:=match m with | .paired=>true | _=>false
def fields (m:TokenTagStream.Mode) (k b w V n idx:ℕ):Fin 12→List Bool:=
  DescriptorFields.fields (DescriptorFields.base (paired m) k b w V) (bits V n).reverse (List.replicate idx false)
def persistent (pre:List ℕ) (tableI tableM wire:List Bool):Bank→List Bool
  | .core (.raw .prefix)=>RawTokenStream.prefixWire pre
  | .core (.desc .tableI)=>tableI
  | .core (.desc .tableM)=>tableM
  | .writer none=>wire
  | _=>[]
theorem context_fields (m:TokenTagStream.Mode) (l N C x y c i j a d k b w V n idx:ℕ):
    (fun t=>context (paired m) l N C x y c i j a d k b w V n idx (writerRoute t))=fields m k b w V n idx:=by
  funext t
  fin_cases t <;> first | rfl | exact OnesWire.bits_zero_word w
theorem persistent_empty (pre:List ℕ) (tableI tableM wire:List Bool) (b:Bank)
    (h:DescriptorRetire.keep b=false):persistent pre tableI tableM wire b=[]:=by
  cases b with
  | writer b=>cases b <;> simp_all [DescriptorRetire.keep,persistent]
  | core b=>cases b with
    | raw b=>cases b <;> simp_all [DescriptorRetire.keep,persistent]
    | desc b=>cases b <;> simp_all [DescriptorRetire.keep,persistent]
    | _=>rfl

def prepared {R C N:ℕ} (m:TokenTagStream.Mode) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (x y:Fin R) (c:Fin C) (i j a d:ℕ) (pre:List ℕ)
    (l k b w V n idx:ℕ) (wire:List Bool):Bank→List Bool:=
  (DescriptorJob.input m I marks x y c i j a d pre l b w (fields m k b w V n idx) wire).stk

theorem prep_scratch {R C N:ℕ} (m:TokenTagStream.Mode) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (x y:Fin R) (c:Fin C) (i j a d:ℕ) (pre:List ℕ)
    (l k b w V n idx:ℕ) (wire:List Bool) (bank:Bank) (hb:DescriptorRetire.keep bank=false):
    context (paired m) l N C x.val y.val c.val i j a d k b w V n idx (route bank)=
      prepared m I marks x y c i j a d pre l k b w V n idx wire bank :=by
  cases bank with
  | writer bank=>
    cases bank with
    | none=>contradiction
    | some t=>
      have h:=congrFun (context_fields m l N C x.val y.val c.val i j a d k b w V n idx) t
      change context (paired m) l N C x.val y.val c.val i j a d k b w V n idx (writerRoute t) = (DescriptorJob.ready (fields m k b w V n idx) wire) (some t)
      rw [h]
      unfold DescriptorJob.ready FieldPacket.owners
      by_cases ht:t=4
      · subst t;rfl
      · simp [Function.update_of_ne ht]
  | core bank=>
    cases bank with
    | raw b=>cases b <;> simp_all [DescriptorRetire.keep,context,route,prepared,DescriptorJob.input,DescriptorJob.owners,DescriptorFactor.input,DescriptorFactor.owners,RawTokenStream.input,RawTokenStream.cfg,RawTokenStream.owners,RowLookup.tokens]
    | desc b=>cases b <;> simp_all [DescriptorRetire.keep,context,route,prepared,DescriptorJob.input,DescriptorJob.owners,DescriptorFactor.input,DescriptorFactor.owners,DescriptorMask.input,DescriptorMask.cfg,DescriptorMask.owners,RowLookup.tokens]
    | tag b=>
      cases b with
      | force b=>cases b <;> rfl
      | tag t=>cases t with
        | dense q=>cases q with
          | horner u=>cases u <;> rfl
          | _=>rfl
        | _=>rfl
      | _=>rfl
    | factor b=>
      cases b with
      | mono b=>cases b <;> rfl
      | _=>rfl

theorem prep_keep {R C N:ℕ} (m:TokenTagStream.Mode) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (x y:Fin R) (c:Fin C) (i j a d:ℕ) (pre:List ℕ)
    (l k b w V n idx:ℕ) (wire:List Bool) (bank:Bank) (hb:DescriptorRetire.keep bank=true):
    persistent pre (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) wire bank=
      prepared m I marks x y c i j a d pre l k b w V n idx wire bank :=by
  cases bank with
  | writer bank=>cases bank <;> simp_all [DescriptorRetire.keep,persistent,prepared,DescriptorJob.input,DescriptorJob.owners,DescriptorJob.ready,FieldPacket.owners]
  | core bank=>cases bank with
    | raw b=>cases b <;> simp_all [DescriptorRetire.keep,persistent,prepared,DescriptorJob.input,DescriptorJob.owners,DescriptorFactor.input,DescriptorFactor.owners,RawTokenStream.input,RawTokenStream.cfg,RawTokenStream.owners]
    | desc b=>cases b <;> simp_all [DescriptorRetire.keep,persistent,prepared,DescriptorJob.input,DescriptorJob.owners,DescriptorFactor.input,DescriptorFactor.owners,DescriptorMask.input,DescriptorMask.cfg,DescriptorMask.owners]
    | _=>contradiction

noncomputable def routes:Fin K→Fin 20:=route ∘ DescriptorRetire.slots

theorem Kpos:0<K:=by
  classical
  have h:Nonempty (FiniteDrain.Scratch DescriptorRetire.keep):=
    ⟨⟨.writer (some 0),rfl⟩⟩
  exact Fintype.card_pos_iff.mpr h
noncomputable def actualMachine:=FiniteFanout.machine (S:=20) DescriptorRetire.slots
  (FiniteDrain.scratchSlots_inj DescriptorRetire.keep) routes
theorem encoded_setup {R C N:ℕ} (m:TokenTagStream.Mode) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (x y:Fin R) (c:Fin C) (i j a d:ℕ) (pre:List ℕ)
    (l k b w V n idx:ℕ) (wire:List Bool):
    let child:=persistent pre (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) wire
    let src:=context (paired m) l N C x.val y.val c.val i j a d k b w V n idx
    ∃ z,Ticks (TM2.step actualMachine) (LocalRouteCopy.priceFrom routes ⟨0,Kpos⟩ src)
      (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase K))) none child src) z ∧
      z.l=some .done ∧ z.var=none ∧
      (∀ q,z.stk (.child q)=prepared m I marks x y c i j a d pre l k b w V n idx wire q) ∧
      (∀ i,z.stk (.source i)=src i) ∧ z.stk .work=[] :=by
  intro child src
  have hEmpty:∀ j,child (DescriptorRetire.slots j)=[]:=by
    intro j
    apply persistent_empty
    exact (FiniteDrain.scratchSlots_exact DescriptorRetire.keep _).mp ⟨j,rfl⟩
  obtain ⟨z,h,hq,hv,hs,hc,hsrc,hw⟩:=FiniteFanout.encoded_active DescriptorRetire.slots
    (FiniteDrain.scratchSlots_inj DescriptorRetire.keep) routes child src Kpos hEmpty
  refine ⟨z,h,hq,hv,?_,hsrc,hw⟩
  intro q
  cases hk:DescriptorRetire.keep q
  · obtain ⟨qidx,rfl⟩:=(FiniteDrain.scratchSlots_exact DescriptorRetire.keep q).mpr hk
    change z.stk (.child (DescriptorRetire.slots qidx))=_
    rw [hs]
    exact prep_scratch m I marks x y c i j a d pre l k b w V n idx wire _ hk
  · rw [hc _ (by intro j e;have h:DescriptorRetire.keep q=false:=(FiniteDrain.scratchSlots_exact _ _).mp ⟨j,e⟩;rw [hk] at h;contradiction)]
    exact prep_keep m I marks x y c i j a d pre l k b w V n idx wire _ hk
end SharpSparseBases.Algorithm.Binary.DescriptorContext
