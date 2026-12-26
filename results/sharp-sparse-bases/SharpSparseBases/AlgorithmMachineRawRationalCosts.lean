module
public import SharpSparseBases.AlgorithmMachineRawRationalWide
public import SharpSparseBases.AlgorithmMachineAxisClearedCostWire
public import SharpSparseBases.AlgorithmMachineRawSeedWords
import Mathlib.Tactic

/-! Exact paid rational cost setup from raw axis numerators/denominators
and unary sizes. Common denominator, cleared axis words, repeated
per-label costs and the two zero words are actual output owners. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawRationalCosts
open SharpSparseBases.Algorithm AxisClearedWeights
open Turing StackLinker Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank (h:ℕ)
  | axis (i:Fin h) | num (i:Fin h) | den (i:Fin h) | cleared (i:Fin h)
  | seedWord | unit | zeroNum | zeroCount | D | Dforward | productUnit | stream | weights
  | seedSaved | wireTemp (k:AxisDenomWire.Bank h) | productTemp (k:AxisDenomProduct.Bank)
  | clearTemp (k:AxisClearLoop.Bank h) | copyTemp (k:CopyWord.Bank) | costTemp (k:AxisClearedCostWire.Bank h)
deriving DecidableEq,Repr,Fintype
inductive Phase (h:ℕ)
  | seed (q:RawSeedWords.Phase) | seedCopy (q:CopyWord.Phase)
  | wire (q:AxisDenomWire.Phase h) | product (q:AxisDenomProduct.Phase)
  | clear (q:AxisClearLoop.Phase h) | dCopy (q:CopyWord.Phase)
  | zeroCopy (q:CopyWord.Phase) | costs (q:AxisClearedCostWire.Phase h) | done
deriving DecidableEq,Repr
instance (h:ℕ):Inhabited (Phase h):=⟨.done⟩
abbrev Alphabet (h:ℕ) (_:Bank h):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (h:ℕ):=TM2.Cfg (Alphabet h) (Phase h) Register
abbrev Stmt (h:ℕ):=TM2.Stmt (Alphabet h) (Phase h) Register
variable {h:ℕ}
def seedSlot:InitialMaskField.Bank→Bank h
  | .input=>.seedWord | .saved=>.seedSaved | .mask=>.zeroNum | .radix=>.unit
def seedCopySlot:CopyWord.Bank→Bank h
  | .source=>.unit | .reverseCopy=>.productUnit | k=>.copyTemp k
def dCopySlot:CopyWord.Bank→Bank h
  | .source=>.Dforward | .reverseCopy=>.D | k=>.copyTemp k
def zeroCopySlot:CopyWord.Bank→Bank h
  | .source=>.zeroNum | .forwardCopy=>.zeroCount | k=>.copyTemp k
def wireSlot:AxisDenomWire.Bank h→Bank h
  | .word i=>.den i | .out=>.stream | k=>.wireTemp k
def productSlot:AxisDenomProduct.Bank→Bank h
  | .source=>.stream | .child (.inl .multiplier)=>.productUnit | .child (.inr true)=>.Dforward | k=>.productTemp k
def clearSlot:AxisClearLoop.Bank h→Bank h
  | .den=>.stream | .axis i .out=>.cleared i
  | .axis i .numerator=>.num i
  | k=>.clearTemp k
def costsSlot:AxisClearedCostWire.Bank h→Bank h
  | .axis i=>.axis i | .weight i=>.cleared i | .out=>.weights | k=>.costTemp k
def seedBack:Bank h→InitialMaskField.Bank | .seedWord=>.input | .seedSaved=>.saved | .zeroNum=>.mask | _=>.radix
theorem seed_inverse:Function.LeftInverse (seedBack (h:=h)) seedSlot:=by
  intro k
  cases k <;> rfl
def seedLayout (h:ℕ):Layout InitialMaskField.Alphabet (Alphabet h):=⟨⟨seedSlot,seed_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def seedCopyBack:Bank h→CopyWord.Bank | .unit=>.source | .productUnit=>.reverseCopy | .copyTemp k=>k | _=>.source
theorem seedCopy_inverse:Function.LeftInverse (seedCopyBack (h:=h)) seedCopySlot:=by
  intro k
  cases k <;> rfl
def seedCopyLayout (h:ℕ):Layout CopyWord.Alphabet (Alphabet h):=⟨⟨seedCopySlot,seedCopy_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def dCopyBack:Bank h→CopyWord.Bank | .Dforward=>.source | .D=>.reverseCopy | .copyTemp k=>k | _=>.source
theorem dCopy_inverse:Function.LeftInverse (dCopyBack (h:=h)) dCopySlot:=by
  intro k
  cases k <;> rfl
def dCopyLayout (h:ℕ):Layout CopyWord.Alphabet (Alphabet h):=⟨⟨dCopySlot,dCopy_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def zeroCopyBack:Bank h→CopyWord.Bank | .zeroNum=>.source | .zeroCount=>.forwardCopy | .copyTemp k=>k | _=>.source
theorem zeroCopy_inverse:Function.LeftInverse (zeroCopyBack (h:=h)) zeroCopySlot:=by
  intro k
  cases k <;> rfl
def zeroCopyLayout (h:ℕ):Layout CopyWord.Alphabet (Alphabet h):=⟨⟨zeroCopySlot,zeroCopy_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def wireBack:Bank h→AxisDenomWire.Bank h | .den i=>.word i | .stream=>.out | .wireTemp k=>k | _=>.out
theorem wire_inverse:Function.LeftInverse (wireBack (h:=h)) wireSlot:=by
  intro k
  cases k <;> rfl
def wireLayout (h:ℕ):Layout (@AxisDenomWire.Alphabet h) (Alphabet h):=⟨⟨wireSlot,wire_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def productBack:Bank h→AxisDenomProduct.Bank | .stream=>.source | .productUnit=>.child (.inl .multiplier) | .Dforward=>.child (.inr true) | .productTemp k=>k | _=>.source
theorem product_inverse:Function.LeftInverse (productBack (h:=h)) productSlot:=by
  intro k
  cases k with
  | child k=>cases k with | inl k=>cases k <;> rfl | inr k=>cases k <;> rfl
  | _=>rfl
def productLayout (h:ℕ):Layout AxisDenomProduct.Alphabet (Alphabet h):=⟨⟨productSlot,product_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def clearBack:Bank h→AxisClearLoop.Bank h | .stream=>.den | .cleared i=>.axis i .out | .num i=>.axis i .numerator | .clearTemp k=>k | _=>.den
theorem clear_inverse:Function.LeftInverse (clearBack (h:=h)) clearSlot:=by
  intro k
  cases k with
  | axis i k=>cases k <;> rfl
  | _=>rfl
def clearLayout (h:ℕ):Layout (@AxisClearLoop.Alphabet h) (Alphabet h):=⟨⟨clearSlot,clear_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def costsBack:Bank h→AxisClearedCostWire.Bank h | .axis i=>.axis i | .cleared i=>.weight i | .weights=>.out | .costTemp k=>k | _=>.out
theorem costs_inverse:Function.LeftInverse (costsBack (h:=h)) costsSlot:=by
  intro k
  cases k <;> rfl
def costsLayout (h:ℕ):Layout (AxisClearedCostWire.Alphabet h) (Alphabet h):=⟨⟨costsSlot,costs_inverse.injective⟩,fun _=>Equiv.refl Bool⟩

def clearStart (h:ℕ):Phase h:=if hh:0<h then .clear (.run ⟨0,hh⟩ (.seed ⟨0,hh⟩)) else .done
def machine :Phase h→Stmt h
  | .seed q=>relocate (seedLayout h) Phase.seed (fun _=>.seedCopy (.read true)) (RawSeedWords.machine q)
  | .seedCopy q=>relocate (seedCopyLayout h) Phase.seedCopy (fun _=>.wire (AxisDenomWire.start h)) (CopyWord.machine q)
  | .wire q=>relocate (wireLayout h) Phase.wire (fun _=>.product (.copy (.read false))) (AxisDenomWire.machine q)
  | .product q=>relocate (productLayout h) Phase.product (fun _=>clearStart h) (AxisDenomProduct.machine q)
  | .clear q=>relocate (clearLayout h) Phase.clear (fun _=>.dCopy (.read true)) (AxisClearLoop.machine q)
  | .dCopy q=>relocate (dCopyLayout h) Phase.dCopy (fun _=>.zeroCopy (.read false)) (CopyWord.machine q)
  | .zeroCopy q=>relocate (zeroCopyLayout h) Phase.zeroCopy (fun _=>.costs (AxisClearedCostWire.phaseAt h h)) (CopyWord.machine q)
  | .costs q=>relocate (costsLayout h) Phase.costs (fun _=>.done) (AxisClearedCostWire.machine q)
  | .done=>.halt
structure Data (h:ℕ) where
  sizes:Fin h→ℕ
  nums:Fin h→List Bool
  dens:Fin h→List Bool
  values:Fin h→List Bool:=fun _=>[]
  seed:List Bool
  unit:List Bool:=[]
  zeroNum:List Bool:=[]
  zeroCount:List Bool:=[]
  D:List Bool:=[]
  Dforward:List Bool:=[]
  productUnit:List Bool:=[]
  stream:List Bool:=[]
  weights:List Bool:=[]
def owners (a:Data h):Bank h→List Bool
  | .axis i=>List.replicate (a.sizes i) true | .num i=>a.nums i | .den i=>a.dens i | .cleared i=>a.values i
  | .seedWord=>a.seed | .unit=>a.unit | .zeroNum=>a.zeroNum | .zeroCount=>a.zeroCount
  | .D=>a.D | .Dforward=>a.Dforward | .productUnit=>a.productUnit | .stream=>a.stream | .weights=>a.weights | _=>[]
def cfg (p:Option (Phase h)) (a:Data h):Cfg h:=⟨p,none,owners a⟩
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



variable {d:ℕ}
def rawData (sizes:Fin (d+2)→ℕ) (fr:Fin (d+2)→Fraction) (w N:ℕ):Data (d+2):=
  { sizes:=sizes, nums:=fun i=>bits w (fr i).numerator.toNat,
    dens:=fun i=>bits w (fr i).denominator, seed:=bits w N }
def seedData (a:Data h) (w:ℕ):Data h:={a with unit:=bits w 1,zeroNum:=bits w 0}
def unitData (a:Data h) (w:ℕ):Data h:={a with productUnit:=(bits w 1).reverse}
def wireData (a:Data h) (ds:List Bool):Data h:={a with stream:=ds}
def productData (a:Data h) (w D:ℕ):Data h:={a with productUnit:=[],Dforward:=bits w D}
def clearData (a:Data h) (w:ℕ) (v:Fin h→ℕ):Data h:={a with values:=fun i=>bits w (v i)}
def DData (a:Data h) (w D:ℕ):Data h:={a with D:=(bits w D).reverse}
def zeroData (a:Data h) (w:ℕ):Data h:={a with zeroCount:=bits w 0}
def costsData (a:Data h) (words:List Bool):Data h:={a with weights:=words}
def dsWire (fr:Fin (d+2)→Fraction) (w:ℕ):List Bool:=MultiplierProduct.wire w (AxisSelectedWeight.ds fr)
def values (sizes:Fin (d+2)→ℕ) (fr:Fin (d+2)→Fraction):List ℕ:=AxisClearedCostWire.costs sizes (cleared fr)
def input (sizes:Fin (d+2)→ℕ) (fr:Fin (d+2)→Fraction) (w N:ℕ):Cfg (d+2):=
  cfg (some (.seed (.field (.read true)))) (rawData sizes fr w N)
def finalData (sizes:Fin (d+2)→ℕ) (fr:Fin (d+2)→Fraction) (w N:ℕ):Data (d+2):=
  costsData (zeroData (DData (clearData (productData (wireData (unitData (seedData (rawData sizes fr w N) w) w)
    (dsWire fr w)) w (common fr)) w (cleared fr)) w (common fr)) w) (WeightScan.rawWeights w (values sizes fr))
def output (sizes:Fin (d+2)→ℕ) (fr:Fin (d+2)→Fraction) (w N:ℕ):Cfg (d+2):=cfg none (finalData sizes fr w N)

theorem encoded (sizes:Fin (d+2)→ℕ) (fr:Fin (d+2)→Fraction) (w N:ℕ)
    (hw:0<w) (hn:∀i,0≤(fr i).numerator)
    (hnum:∀i,(fr i).numerator.toNat<2^w) (hden:∀i,(fr i).denominator<2^w)
    (hC:∀i,cleared fr i<2^w) (hD:common fr<2^w):
    ∃ t≤ (2*w+5)+(2*w+3)+((d+2)*(2*w+4)+(dsWire fr w).length+4)+
      (3*(dsWire fr w).length+4+(d+2)*(20*w^2+21*w+9)+w+4)+
      ((d+2)*AxisClearLoop.axisPrice (d+2) w (dsWire fr w).length+1)+
      (2*w+3)+(3*w+4)+((List.ofFn sizes).sum*(6*w+11)+3*(d+2)+1)+1,
      Ticks (TM2.step machine) t (input sizes fr w N) (output sizes fr w N):=by
  let a0:=rawData sizes fr w N
  let a1:=seedData a0 w
  let a2:=unitData a1 w
  let a3:=wireData a2 (dsWire fr w)
  let a4:=productData a3 w (common fr)
  let a5:=clearData a4 w (cleared fr)
  let a6:=DData a5 w (common fr)
  let a7:=zeroData a6 w
  let a8:=costsData a7 (WeightScan.rawWeights w (values sizes fr))
  have h1:Ticks (TM2.step machine) (2*w+5) (cfg (some (.seed (.field (.read true)))) a0) (cfg (some (.seedCopy (.read true))) a1):=by
    apply liftExact (seedLayout (d+2)) Phase.seed (fun _=>.seedCopy (.read true)) (RawSeedWords.machine) (fun _=>rfl) (RawSeedWords.encoded_binary w N hw)
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> rfl
    · funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> rfl
    · intro j hj;cases j with
      | unit=>exact False.elim (hj (.radix) rfl)
      | zeroNum=>exact False.elim (hj (.mask) rfl)
      | _=>rfl
  have hr2:=CopyWord.encoded_reverse_copy (bits w 1) none
  rw [bits_length] at hr2
  have h2:Ticks (TM2.step machine) (2*w+3) (cfg (some (.seedCopy (.read true))) a1) (cfg (some (.wire (AxisDenomWire.start (d+2)))) a2):=by
    apply liftExact (seedCopyLayout (d+2)) Phase.seedCopy (fun _=>.wire (AxisDenomWire.start (d+2))) (CopyWord.machine) (fun _=>rfl) hr2
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> rfl
    · funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> rfl
    · intro j hj;cases j with
      | productUnit=>exact False.elim (hj (.reverseCopy) rfl)
      | _=>rfl
  obtain ⟨n3,hn3,hr3⟩:=AxisDenomWire.encoded_wire (fun i=>bits w (fr i).denominator) w (fun i=>by simp [bits_length])
  rw [AxisDenomWire.records_source] at hr3
  change _≤_ at hn3
  have h3len:(AxisDenomWire.records (fun i=>bits w (fr i).denominator)).length≤(dsWire fr w).length:=by
    have H:=AxisDenomWire.records_source w (fun i=> (fr i).denominator)
    have hl:=congrArg List.length H
    simp only [List.length_append,List.length_singleton] at hl
    exact (Nat.le_succ _).trans_eq (by simpa [dsWire,AxisSelectedWeight.ds] using hl)
  have h3:Ticks (TM2.step machine) (n3) (cfg (some (.wire (AxisDenomWire.start (d+2)))) a2) (cfg (some (.product (.copy (.read false)))) a3):=by
    apply liftExact (wireLayout (d+2)) Phase.wire (fun _=>.product (.copy (.read false))) (@AxisDenomWire.machine (d+2)) (fun _=>rfl) hr3
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> rfl
    · funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> rfl
    · intro j hj;cases j with
      | stream=>exact False.elim (hj (.out) rfl)
      | _=>rfl
  obtain ⟨n4,hn4,hr4⟩:=AxisDenomProduct.encoded_source_common_wide fr w hw hden hD
  have h4len:(AxisSelectedWeight.ds fr).length=d+2:=by simp [AxisSelectedWeight.ds]
  rw [h4len] at hn4
  have h4:Ticks (TM2.step machine) (n4) (cfg (some (.product (.copy (.read false)))) a3) (cfg (some (clearStart (d+2))) a4):=by
    apply liftExact (productLayout (d+2)) Phase.product (fun _=>clearStart (d+2)) (AxisDenomProduct.machine) (fun _=>rfl) hr4
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
      cases k with
      | child k=>
        cases k with
        | inl k=>cases k <;> rfl
        | inr k=>cases k <;> rfl
      | _=>rfl
    · funext k;change List.map id _=_;rw [List.map_id]
      cases k with
      | child k=>
        cases k with
        | inl k=>cases k <;> rfl
        | inr k=>cases k <;> rfl
      | _=>rfl
    · intro j hj;cases j with
      | productUnit=>exact False.elim (hj (.child (.inl .multiplier)) rfl)
      | Dforward=>exact False.elim (hj (.child (.inr true)) rfl)
      | _=>rfl
  obtain ⟨n5,hn5,hr5⟩:=AxisClearLoop.encoded_source_clear_wide fr w hn hnum hden hC
  have h5:Ticks (TM2.step machine) (n5) (cfg (some (.clear (.run (0:Fin (d+2)) (.seed 0)))) a4) (cfg (some (.dCopy (.read true))) a5):=by
    apply liftExact (clearLayout (d+2)) Phase.clear (fun _=>.dCopy (.read true)) (@AxisClearLoop.machine (d+2)) (fun _=>rfl) hr5
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
      cases k with
      | axis i k=>
        cases k with
        | selected k=>
          cases k with
          | inl k=>
            cases k with
            | inl k=>cases k with | inl k=>cases k <;> rfl | inr k=>cases k <;> rfl
            | inr k=>cases k; rfl
          | inr k=>cases k <;> rfl
        | _=>rfl
      | den=>rfl
    · funext k;change List.map id _=_;rw [List.map_id]
      cases k with
      | axis i k=>
        cases k with
        | selected k=>
          cases k with
          | inl k=>
            cases k with
            | inl k=>cases k with | inl k=>cases k <;> rfl | inr k=>cases k <;> rfl
            | inr k=>cases k; rfl
          | inr k=>cases k <;> rfl
        | _=>rfl
      | den=>rfl
    · intro j hj;cases j with
      | cleared i=>exact False.elim (hj (.axis i .out) rfl)
      | _=>rfl
  have hr6:=CopyWord.encoded_reverse_copy (bits w (common fr)) none
  rw [bits_length] at hr6
  have h6:Ticks (TM2.step machine) (2*w+3) (cfg (some (.dCopy (.read true))) a5) (cfg (some (.zeroCopy (.read false))) a6):=by
    apply liftExact (dCopyLayout (d+2)) Phase.dCopy (fun _=>.zeroCopy (.read false)) (CopyWord.machine) (fun _=>rfl) hr6
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> rfl
    · funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> rfl
    · intro j hj;cases j with
      | D=>exact False.elim (hj (.reverseCopy) rfl)
      | _=>rfl
  have hr7:=CopyWord.encoded_forward_copy (bits w 0) none
  rw [bits_length] at hr7
  have h7:Ticks (TM2.step machine) (3*w+4) (cfg (some (.zeroCopy (.read false))) a6) (cfg (some (.costs (AxisClearedCostWire.phaseAt (d+2) (d+2)))) a7):=by
    apply liftExact (zeroCopyLayout (d+2)) Phase.zeroCopy (fun _=>.costs (AxisClearedCostWire.phaseAt (d+2) (d+2))) (CopyWord.machine) (fun _=>rfl) hr7
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> rfl
    · funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> rfl
    · intro j hj;cases j with
      | zeroCount=>exact False.elim (hj (.forwardCopy) rfl)
      | _=>rfl
  have hr8:=AxisClearedCostWire.encoded_bits sizes w (cleared fr)
  rw [AxisClearedCostWire.price_bits] at hr8
  have h8:Ticks (TM2.step machine) (((List.ofFn sizes).sum*(6*w+11)+3*(d+2)+1)) (cfg (some (.costs (AxisClearedCostWire.phaseAt (d+2) (d+2)))) a7) (cfg (some (.done)) a8):=by
    apply liftExact (costsLayout (d+2)) Phase.costs (fun _=>.done) (AxisClearedCostWire.machine) (fun _=>rfl) hr8
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> rfl
    · funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> rfl
    · intro j hj;cases j with
      | weights=>exact False.elim (hj (.out) rfl)
      | _=>rfl
  have h9:Ticks (TM2.step machine) 1 (cfg (some .done) a8) (cfg none a8):=ticks_one rfl
  have he:cfg (some (clearStart (d+2))) a4=cfg (some (.clear (.run (0:Fin (d+2)) (.seed 0)))) a4:=rfl
  rw [he] at h4
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6) h7) h8) h9⟩
  simp only [dsWire] at *
  omega
end SharpSparseBases.Algorithm.Binary.RawRationalCosts
