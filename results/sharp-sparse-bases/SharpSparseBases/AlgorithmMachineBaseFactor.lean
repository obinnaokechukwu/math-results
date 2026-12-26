module
public import SharpSparseBases.AlgorithmMachineBaseRow

/-! # Physical base row followed by every coefficient DP stage.
The generated row and retained zero template are shared bank aliases,
not copied into another configuration. The raw degree wire is framed
through initialization and consumed by the actual factor machine. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.BaseFactor
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open StackLinker CountedStackCompiler

abbrev Bank := FactorLoop.Bank ⊕ Bool
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | base (p : BaseRow.Phase) | reset | factor (p : FactorLoop.Phase) | done
deriving DecidableEq, Repr
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def baseSlot : BaseRow.Bank→Bank
  | .count=>.inr false | .temp=>.inr true
  | .row=>.inl FactorBridge.rowBank | .zero=>.inl .zero
def baseLayout : Layout BaseRow.Alphabet Alphabet :=
  ⟨⟨baseSlot,by intro a b h; cases a <;> cases b <;> simp_all [baseSlot,FactorBridge.rowBank]⟩,
    fun _=>Equiv.refl Bool⟩
def factorLayout : Layout FactorLoop.Alphabet Alphabet :=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .base p=>relocate baseLayout Phase.base (fun _=>.reset) (BaseRow.machine p)
  | .reset=>.load (fun _=>none) (.goto fun _=>.factor (.bridge .scan))
  | .factor p=>relocate factorLayout Phase.factor (fun _=>.done) (FactorLoop.machine p)
  | .done=>.halt

def owners (count temp : List Bool) (s : ∀ b,List (FactorLoop.Alphabet b)) :
    ∀ b,List (Alphabet b)
  | .inl b=>s b | .inr false=>count | .inr true=>temp
def input (D w : ℕ) (wire : List Bool) : Cfg :=
  ⟨some (.base .next),none,owners (List.replicate D false) []
    (RowBridge.owners [] [] wire (RowLoop.zeroWord w) [] [] [])⟩
def output (w : ℕ) (row : List Bool) : Cfg :=
  ⟨none,some false,owners [] [] (FactorLoop.output w row).stk⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | base p=>rw [machine,relocate_calls]; exact (BaseRow.stack_calls p).trans (by decide)
  | factor p=>rw [machine,relocate_calls]; exact FactorLoop.stack_calls p
  | reset=>decide
  | done=>decide

private theorem base_view (caps : Degree) (w : ℕ) (wire : List Bool) :
    Related baseLayout Phase.base (fun _=>.reset)
      (BaseRow.cfg (some .next) none (List.replicate (degrees caps).length false)
      (List.replicate w false) [] []) (input (degrees caps).length w wire) := by
  refine ⟨rfl,rfl,?_⟩
  funext k
  cases k <;> simp [project,baseLayout,baseSlot,input,owners,BaseRow.cfg,BaseRow.owners,
    RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners,FactorBridge.rowBank,RowLoop.zeroWord]

private theorem factor_view (s : ∀ b,List (Alphabet b)) (w : ℕ) (row wire : List Bool)
    (v : project baseLayout s=BaseRow.owners [] (List.replicate w false) [] row)
    (hf : ∀ b, (∀ k, b≠baseLayout.slot k)→
      s b=(input 0 w wire).stk b) :
    project factorLayout s=RowBridge.owners row [] wire (RowLoop.zeroWord w) [] [] [] := by
  funext b
  change (s (.inl b)).map id=_
  rw [List.map_id_fun]
  by_cases hz : b=.zero
  · subst b
    have h:=congrFun v BaseRow.Bank.zero
    simpa [project,baseLayout,baseSlot,BaseRow.owners,RowBridge.owners,RowLoop.zeroWord] using h
  by_cases hr : b=FactorBridge.rowBank
  · subst b
    have h:=congrFun v BaseRow.Bank.row
    simpa [project,baseLayout,baseSlot,BaseRow.owners,FactorBridge.rowBank,
      RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners] using h
  have hn : ∀ k, Sum.inl b≠baseLayout.slot k := by
    intro k e
    cases k with
    | count=>cases e
    | temp=>cases e
    | zero=>exact hz (Sum.inl.inj e)
    | row=>exact hr (Sum.inl.inj e)
  rw [hf (.inl b) hn]
  cases b with
  | zero=>exact False.elim (hz rfl)
  | core b=>
    cases b with
    | stream=>rfl
    | core b=>
      cases b with
      | row=>exact False.elim (hr rfl)
      | mulAdd k=>cases k <;> first | rfl | (rename_i j;cases j <;> rfl)
      | _=>rfl
  | _=>rfl

theorem encoded (caps : Degree) (fs : List Factor) (T W M : ℕ)
    (hT : ∀ f∈fs,f.length≤2^T) (hW : ∀ f∈fs,∀ m∈f,m.2≤2^W)
    (hM : ∀ f∈fs,f.length≤M) :
    let w:=FactorLoop.commonWidth fs T W
    let D:=(degrees caps).length
    ∃ n≤D*(2*w+3)+5+FactorLoop.factorMajorant w D M fs.length,
      Ticks (TM2.step machine) n (input D w (FactorLoop.rawDPWire w caps fs))
        (output w (encodeRow w (coefficientDP caps fs))) := by
  intro w D
  let wire:=FactorLoop.rawDPWire w caps fs
  let row:=encodeRow w (baseTable caps)
  have hw : 0<w := by simp [w,FactorLoop.commonWidth]
  have hb:=BaseRow.build_base_row caps w hw
  obtain ⟨s,hs,hv,hframe⟩:=halt_to_next baseLayout Phase.base (fun _=>.reset)
    BaseRow.machine machine (fun _=>rfl) hb (base_view caps w wire)
  have hframe' : ∀ b, (∀ k,b≠baseLayout.slot k)→s b=(input 0 w wire).stk b := by
    intro b h
    rw [hframe b h]
    cases b with
    | inl b=>rfl
    | inr b=>
      cases b
      · exact False.elim (h BaseRow.Bank.count rfl)
      · exact False.elim (h BaseRow.Bank.temp rfl)
  have hv':project baseLayout s=BaseRow.owners [] (List.replicate w false) [] row := hv
  have hp:=factor_view s w row wire hv' hframe'
  have hreset : TM2.step machine ⟨some .reset,some false,s⟩=
    some ⟨some (.factor (.bridge .scan)),none,s⟩ := rfl
  obtain ⟨n,hn,ht⟩:=FactorLoop.actual_DP_loop caps fs T W hT hW
  have hrel : Related factorLayout Phase.factor (fun _=>.done)
      (FactorLoop.input w row (FactorLoop.preparedFactors w caps fs))
      ⟨some (.factor (.bridge .scan)),none,s⟩ := by
    refine ⟨rfl,rfl,?_⟩
    rw [hp]
    unfold FactorLoop.input
    rw [FactorLoop.preparedFactors_wire]
  obtain ⟨u,hu,hout,hf⟩:=halt_to_next factorLayout Phase.factor (fun _=>.done)
    FactorLoop.machine machine (fun _=>rfl) ht hrel
  have he : u=(output w (encodeRow w (coefficientDP caps fs))).stk := by
    funext b
    cases b with
    | inl b=>
      have h:=congrFun hout b
      change (u (.inl b)).map id=(FactorLoop.output w (encodeRow w (coefficientDP caps fs))).stk b at h
      rw [List.map_id_fun] at h
      exact h
    | inr b=>
      rw [hf (.inr b) (by intro k e;cases e)]
      cases b
      · have h:=congrFun hv BaseRow.Bank.count
        simpa [project,baseLayout,baseSlot,output,owners,BaseRow.cfg,BaseRow.owners] using h
      · have h:=congrFun hv BaseRow.Bank.temp
        simpa [project,baseLayout,baseSlot,output,owners,BaseRow.cfg,BaseRow.owners] using h
  have hend : TM2.step machine ⟨some .done,some false,u⟩=
      some (output w (encodeRow w (coefficientDP caps fs))) := by
    rw [he]
    rfl
  refine ⟨D*(2*w+3)+3+1+n+1,?_,ticks_join (ticks_join (ticks_join hs (ticks_one hreset)) hu) (ticks_one hend)⟩
  have hn':=hn.trans (FactorLoop.preparedFactors_price w M caps fs hM)
  change n≤FactorLoop.factorMajorant w D M fs.length at hn'
  omega

end SharpSparseBases.Algorithm.Binary.BaseFactor
