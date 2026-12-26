module
public import SharpSparseBases.AlgorithmMachineCompactFactor
public import SharpSparseBases.AlgorithmMachineAddressSourceClock
public import SharpSparseBases.AlgorithmMachineQueryAddress

/-! Full compact coefficient preparation on one finite physical stack
array: one key source -> flat table/count, compact factor list -> actual
raw action records, actions -> literal prepared coefficient wire,
copy unary width then compute real requested coefficient offset. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactPrep
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

inductive Bank
  | core (k : CompactFactor.Bank) | keyScratch (k : CompactKeyTable.Bank)
  | addrScratch (k : AddressTerm.Bank) | queryScratch (k : AddressScan.Bank)
  | table | count | dpWire | offset | queryWidth | queryWord | queryReverse | queryFlat | copyWork
deriving DecidableEq, Repr, Fintype
inductive Phase
  | key (p : CompactKeyTable.Phase) | compact (p : CompactFactor.Phase)
  | addr (p : AddressAction.Phase) | copy (p : CompactCopy.Phase)
  | query (p : QueryAddress.Phase) | reset | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def keysBank : Bank := .core (.row .keys)
def widthBank : Bank := .core (.row (.entry .template))
def actionBank : Bank := .core (.row CompactRow.streamBank)

def keySlot : CompactKeyTable.Bank→Bank
  | .keys=>keysBank | .table=>.table | .count=>.count | k=>.keyScratch k
def keyLayout : Layout CompactKeyTable.Alphabet Alphabet :=
  ⟨⟨keySlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def compactLayout : Layout CompactFactor.Alphabet Alphabet :=
  ⟨⟨Bank.core,fun _ _ h=>Bank.core.inj h⟩,fun _=>Equiv.refl Bool⟩
def addrSlot : AddressAction.Bank→Bank
  | none=>actionBank
  | some (.scan .table)=>.table
  | some .stream=>.dpWire
  | some k=>.addrScratch k
def addrLayout : Layout AddressAction.Alphabet Alphabet :=
  ⟨⟨addrSlot,by decide⟩,fun _=>Equiv.refl Bool⟩
def copySlot : CompactCopy.Bank→Bank
  | .source=>widthBank | .work=>.copyWork | .out=>.queryWidth
def copyLayout : Layout CompactCopy.Alphabet Alphabet :=
  ⟨⟨copySlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def querySlot : QueryAddress.Bank→Bank
  | .word=>.queryWord | .reverse=>.queryReverse | .scan .table=>.table | .scan .stride=>.queryWidth
  | .scan .offset=>.offset | .scan .query=>.queryFlat | .scan k=>.queryScratch k
def queryLayout : Layout QueryAddress.Alphabet Alphabet :=
  ⟨⟨querySlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h | (rename_i j;cases j <;> cases h) | (rename_i j z;cases j <;> cases z <;> first | rfl | cases h)⟩,fun _=>Equiv.refl Bool⟩

def machine : Phase→Stmt
  | .key p=>relocate keyLayout Phase.key (fun _=>.compact (.read .next)) (CompactKeyTable.machine p)
  | .compact p=>relocate compactLayout Phase.compact (fun _=>.addr .next) (CompactFactor.machine p)
  | .addr p=>relocate addrLayout Phase.addr (fun _=>.copy .take) (AddressAction.machine p)
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.query (.flat .start)) (CompactCopy.machine p)
  | .query p=>relocate queryLayout Phase.query (fun _=>.done) (QueryAddress.machine p)
  | .reset=>.load (fun _=>none) (.goto fun _=>.query (.flat .start))
  | .done=>.halt

def bags (core : CompactFactor.Bank→List Bool) (table count dp offset queryWidth queryWord queryFlat : List Bool) : Bank→List Bool
  | .core k=>core k | .table=>table | .count=>count | .dpWire=>dp | .offset=>offset
  | .queryWidth=>queryWidth | .queryWord=>queryWord | .queryFlat=>queryFlat | _=>[]

def coreInput (b w : ℕ) (caps : Degree) (fs : List Factor) : CompactFactor.Bank→List Bool :=
  (CompactFactor.input b w (degrees caps) (CompactFactor.factorsWire b w fs.reverse) [] [false,false] none).stk
def coreOut (b w : ℕ) (caps : Degree) (fs : List Factor) (out : List Bool) : CompactFactor.Bank→List Bool :=
  (CompactFactor.output b w (degrees caps) (CompactFactor.factorsWire b w fs.reverse) out).stk
def rawTable (b : ℕ) (caps : Degree) : List Bool := AddressScan.records (AddressScan.degreeWords b (baseTable caps))
def unaryD (caps : Degree) : List Bool := List.replicate (degrees caps).length false
def input (b w : ℕ) (caps : Degree) (fs : List Factor) (q : Degree) : Cfg :=
  ⟨some (.key (.read .next)),none,bags (coreInput b w caps fs) [] [] [false] [] [] (AddressPair.degreeSingle b q) []⟩
def output (b w : ℕ) (caps : Degree) (fs : List Factor) (q : Degree) : Cfg :=
  ⟨none,(AddressScan.output b w q (baseTable caps)).var,
    bags (coreOut b w caps fs []) (rawTable b caps) (unaryD caps) (FactorLoop.rawDPWire w caps fs)
      (AddressScan.stride ((AddressScan.expected q (baseTable caps)).2*w)) (AddressScan.stride w) []
      (AddressScan.encodeDegree b q)⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | key p=>rw [machine,relocate_calls];exact (CompactKeyTable.stack_calls p).trans (by decide)
  | compact p=>rw [machine,relocate_calls];exact CompactFactor.stack_calls p
  | addr p=>rw [machine,relocate_calls];exact (AddressAction.stack_calls p).trans (by decide)
  | copy p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | query p=>rw [machine,relocate_calls];exact (QueryAddress.stack_calls p).trans (by decide)
  | reset | done=>decide

/-- A view plus all framed owners determines the full physical array. -/
private theorem owners_unique {K : Type} [DecidableEq K] (e : Layout (fun _ : K=>Bool) Alphabet)
    (s u before : Bank→List Bool) (h : project e s=project e u)
    (hs : ∀ j,(∀ k,j≠e.slot k)→s j=before j)
    (hu : ∀ j,(∀ k,j≠e.slot k)→u j=before j) : s=u := by
  funext j
  by_cases hj : ∃ k,e.slot k=j
  · obtain ⟨k,rfl⟩:=hj
    have hh:=congrFun h k
    dsimp [project] at hh
    have he:=congrArg (List.map (e.symbols k)) hh
    simpa [List.map_map,Function.comp_def] using he
  · have hn : ∀ k,j≠e.slot k := fun k he=>hj ⟨k,he.symm⟩
    exact (hs j hn).trans (hu j hn).symm

private theorem core_stream_frame (b w : ℕ) (caps : Degree) (fs : List Factor) (out₁ out₂ : List Bool)
    (k : CompactFactor.Bank) (h : .core k≠actionBank) :
    coreOut b w caps fs out₁ k=coreOut b w caps fs out₂ k := by
  cases k with
  | row j=>cases j with
    | entry l=>cases l with
      | term m=>cases m with
        | stream=>exact False.elim (h rfl)
        | pair p=>cases p <;> rfl
        | width | coeff | temp=>rfl
      | source | save | template | copyWork=>rfl
    | keys | saved | dummy=>rfl
  | factors | saved | dummy=>rfl

def prepPrice (b w : ℕ) (caps : Degree) (fs : List Factor) (q : Degree) : ℕ :=
  CompactKeyTable.keyPrice b (degrees caps)+CompactFactor.scanPrice b w (degrees caps) fs.reverse 0+
    AddressAction.price b w (baseTable caps) (AddressAction.factorActions caps fs) [false]+(2*w+3)+
    ((3*b+2)*q.length+9+(baseTable caps).length*(4*(q.length*b)+2*w+7)+5)+1

theorem encoded_prep (b w : ℕ) (caps : Degree) (fs : List Factor) (q : Degree)
    (hc : ∀ x∈caps,x<2^b)
    (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hq : ∀ x∈q,x<2^b)
    (hp : ∀ p∈baseTable caps,p.1.length=q.length ∧ ∀ x∈p.1,x<2^b) :
    ∃ n≤prepPrice b w caps fs q,Ticks (TM2.step machine) n (input b w caps fs q) (output b w caps fs q) := by
  let initial:= (input b w caps fs q).stk
  let s₁:=bags (coreInput b w caps fs) (rawTable b caps) (unaryD caps) [false] [] [] (AddressPair.degreeSingle b q) []
  let s₂:=bags (coreOut b w caps fs (AddressAction.actionsWire b w (AddressAction.factorActions caps fs)))
    (rawTable b caps) (unaryD caps) [false] [] [] (AddressPair.degreeSingle b q) []
  let s₃:=bags (coreOut b w caps fs []) (rawTable b caps) (unaryD caps)
    (FactorLoop.rawDPWire w caps fs) [] [] (AddressPair.degreeSingle b q) []
  let s₄:=bags (coreOut b w caps fs []) (rawTable b caps) (unaryD caps)
    (FactorLoop.rawDPWire w caps fs) [] (AddressScan.stride w) (AddressPair.degreeSingle b q) []
  have hk:=CompactKeyTable.encoded_canonical_keys b caps
  have hrel₁ : Related keyLayout Phase.key (fun _=>.compact (.read .next))
      (CompactKeyTable.input (CompactRow.keysWire b (degrees caps)) [] [] [] none) (input b w caps fs q) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (((input b w caps fs q).stk (keySlot k)).map id)=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next keyLayout Phase.key (fun _=>.compact (.read .next))
    CompactKeyTable.machine machine (fun _=>rfl) hk hrel₁
  have he₁ : s=s₁ := by
    apply owners_unique keyLayout s s₁ initial
    · rw [hsv];funext k;change _=(s₁ (keySlot k)).map id;rw [List.map_id];cases k <;> rfl
    · exact hsf
    · intro j hj
      cases j with
      | table=>exact False.elim (hj .table rfl)
      | count=>exact False.elim (hj .count rfl)
      | _=>rfl
  subst s
  have hf₁:=CompactFactor.encoded_factors b w caps fs none (fun f hF m hm=>(hf f hF m hm).1)
  have hrel₂ : Related compactLayout Phase.compact (fun _=>.addr .next)
      (CompactFactor.input b w (degrees caps) (CompactFactor.factorsWire b w fs.reverse) [] [false,false] none)
      ⟨some (.compact (.read .next)),none,s₁⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (s₁ (.core k)).map id=_
    rw [List.map_id];rfl
  obtain ⟨s,hs₂,hsv₂,hsf₂⟩:=halt_to_next compactLayout Phase.compact (fun _=>.addr .next)
    CompactFactor.machine machine (fun _=>rfl) hf₁ hrel₂
  have he₂ : s=s₂ := by
    apply owners_unique compactLayout s s₂ s₁
    · rw [hsv₂]
      funext k;change _=(s₂ (.core k)).map id;rw [List.map_id];rfl
    · exact hsf₂
    · intro j hj
      cases j with
      | core k=>exact False.elim (hj k rfl)
      | _=>rfl
  subst s
  obtain ⟨n,hn,ha⟩:=AddressAction.actual_DP_wire b w caps fs hc hf
  have hrel₃ : Related addrLayout Phase.addr (fun _=>.copy .take)
      (AddressAction.input (AddressAction.actionsWire b w (AddressAction.factorActions caps fs)) (rawTable b caps) [false] none)
      ⟨some (.addr .next),none,s₂⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (s₂ (addrSlot k)).map id=_
    rw [List.map_id]
    cases k with
    | none=>rfl
    | some k=>cases k with
      | scan j=>cases j <;> rfl
      | raw | difference | multiplier | packetRev | stream=>rfl
  obtain ⟨s,hs₃,hsv₃,hsf₃⟩:=halt_to_next addrLayout Phase.addr (fun _=>.copy .take)
    AddressAction.machine machine (fun _=>rfl) ha hrel₃
  have he₃ : s=s₃ := by
    apply owners_unique addrLayout s s₃ s₂
    · rw [hsv₃]
      funext k
      change _=(s₃ (addrSlot k)).map id
      rw [List.map_id]
      cases k with
      | none=>rfl
      | some j=>cases j with
        | scan p=>cases p <;> rfl
        | raw | difference | multiplier | packetRev | stream=>rfl
    · exact hsf₃
    · intro j hj
      cases j with
      | core k=>exact core_stream_frame b w caps fs _ _ k (hj none)
      | dpWire=>exact False.elim (hj (some .stream) rfl)
      | _=>rfl
  subst s
  have hc₁:=CompactCopy.encoded_copy (AddressScan.stride w) [] (some false)
  have hrel₄ : Related copyLayout Phase.copy (fun _=>.query (.flat .start))
      (CompactCopy.cfg .take (some false) (AddressScan.stride w) [] [])
      ⟨some (.copy .take),some false,s₃⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (s₃ (copySlot k)).map id=_;rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs₄,hsv₄,hsf₄⟩:=halt_to_next copyLayout Phase.copy (fun _=>.query (.flat .start))
    CompactCopy.machine machine (fun _=>rfl) hc₁ hrel₄
  have he₄ : s=s₄ := by
    apply owners_unique copyLayout s s₄ s₃
    · rw [hsv₄]
      funext k
      change _=(s₄ (copySlot k)).map id
      rw [List.map_id]
      cases k <;> simp [s₄,copySlot,bags,CompactCopy.owners]; rfl
    · exact hsf₄
    · intro j hj
      cases j with
      | queryWidth=>exact False.elim (hj .out rfl)
      | _=>rfl
  subst s
  obtain ⟨m,hm,hq₁⟩:=QueryAddress.encoded_query b w q (baseTable caps) hq hp
  have hrel₅ : Related queryLayout Phase.query (fun _=>.done)
      (QueryAddress.input b w q (baseTable caps)) ⟨some (.query (.flat .start)),none,s₄⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (s₄ (querySlot k)).map id=_
    rw [List.map_id]
    cases k with
    | word | reverse=>rfl
    | scan j=>cases j <;> rfl
  obtain ⟨s,hs₅,hsv₅,hsf₅⟩:=halt_to_next queryLayout Phase.query (fun _=>.done)
    QueryAddress.machine machine (fun _=>rfl) hq₁ hrel₅
  have he₅ : s=(output b w caps fs q).stk := by
    apply owners_unique queryLayout s (output b w caps fs q).stk s₄
    · rw [hsv₅]
      funext k;change _=((output b w caps fs q).stk (querySlot k)).map id
      rw [List.map_id]
      cases k with
      | word | reverse=>rfl
      | scan j=>cases j <;> rfl
    · exact hsf₅
    · intro j hj
      cases j with
      | offset=>exact False.elim (hj (.scan .offset) rfl)
      | queryFlat=>exact False.elim (hj (.scan .query) rfl)
      | queryWord=>exact False.elim (hj .word rfl)
      | _=>rfl
  subst s
  have hlast : TM2.step machine ⟨some .done,(QueryAddress.output b w q (baseTable caps)).var,
      (output b w caps fs q).stk⟩=some (output b w caps fs q):=rfl
  have hfin:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hs hs₂) hs₃) hs₄) hs₅) (ticks_one hlast)
  refine ⟨_,?_,hfin⟩
  unfold prepPrice
  simp only [AddressScan.stride,List.length_replicate]
  omega

end SharpSparseBases.Algorithm.Binary.CompactPrep
