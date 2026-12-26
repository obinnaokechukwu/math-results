module
public import SharpSparseBases.AlgorithmMachineRawSmallSource
public import SharpSparseBases.AlgorithmAuxiliaryProgram
import Mathlib.Tactic

/-! The literal size-only fallback output in original source table terms.
The sparse binary representative wire denotes the union box of the first
actual cell in each nonempty request. No ambient alphabet expansion is
needed to represent that box. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawLargeSource
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open RawSmallSource
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
abbrev Cell:=GridCell (Fin R) (Fin N) Z

def heads (ss:List (List (Cell (R:=R) (N:=N) (Z:=Z)))):List (Cell (R:=R) (N:=N) (Z:=Z)):=ss.filterMap List.head?
def headsBox (ss:List (List (Cell (R:=R) (N:=N) (Z:=Z)))):GridBox R N Z:=
  (heads ss).foldr (fun p B=>Algorithm.unionGridBox (Algorithm.singleRepresentative p) B) Algorithm.emptyGridBox

theorem headsBox_eq (ss:List (List (Cell (R:=R) (N:=N) (Z:=Z)))) (hs:∀ s∈ss,s≠[]):
    Algorithm.individualRepresentatives ss=some (headsBox ss):=by
  induction ss with
  | nil=>rfl
  | cons s ss ih=>
    cases s with
    | nil=>exact False.elim (hs [] (by simp) rfl)
    | cons a as=>
      have h:=ih (fun s hs'=>hs s (by simp [hs']))
      simp [Algorithm.individualRepresentatives,headsBox,heads,h]

omit [∀i,DecidableEq (Z i)] in
theorem heads_mem (ss:List (List (Cell (R:=R) (N:=N) (Z:=Z)))) (p:Cell (R:=R) (N:=N) (Z:=Z)) (hp:p∈heads ss):∃ s∈ss,p∈s:=by
  obtain ⟨s,hs,he⟩:=List.mem_filterMap.mp hp
  cases s with
  | nil=>simp at he
  | cons a as=>have e:a=p:=Option.some.inj he;subst a;exact ⟨p::as,hs,by simp⟩

theorem reps_map {A:Type} (f:A→SparseRepresentatives.Cell) (ss:List (List A)):
    SparseRepresentatives.reps (ss.map fun s=>s.map f)=(ss.filterMap List.head?).map f:=by
  induction ss with
  | nil=>rfl
  | cons s ss ih=>cases s <;> simp [SparseRepresentatives.reps,List.filterMap_cons,List.head?] at * <;> exact ih

variable [∀i,Fintype (Z i)]
def encodedHead (w:ℕ) (order:∀i,List (Z i)) (p:Cell (R:=R) (N:=N) (Z:=Z)):SparseRepresentatives.Cell:=
  (Recount.sourceCell (GreedyBox.canonicalOrder order) p).map (bits w)
omit [∀i,Fintype (Z i)] in
theorem sourceRaw_heads (order:∀i,List (Z i)) (inc:Fin C→List (Cell (R:=R) (N:=N) (Z:=Z))):
    SparseRepresentatives.reps (sourceRaw order inc)=
      (heads (List.ofFn inc)).map (encodedHead (sourceWidth d N C) order):=by
  have he:sourceRaw order inc=(List.ofFn inc).map (fun s=>s.map (encodedHead (sourceWidth d N C) order)):=by
    simp [sourceRaw,SparseExpand.encodeBinary,Recount.sourceRequests,List.map_ofFn,List.map_map,Function.comp_def]
    rfl
  rw [he,reps_map]
  rfl

theorem encoded_source_large (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hoNodup:∀i,(order i).Nodup)
    (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hlarge:C^(2*(d+2))<N)
    (inc:Fin C→List (Cell (R:=R) (N:=N) (Z:=Z))) (hE:∀i,inc i≠[]):
    let w:=sourceWidth d N C
    let sizes:=axisSizes R N order
    let raw:=sourceRaw order inc
    let S:=RawSmallPrep.size w N C sizes raw
    let B:=headsBox (List.ofFn inc)
    ∃ z:TapeCfg (RawSmallPrep.Alphabet (d+2)) (RawSmallPrep.Phase (d+2)) RawSmallPrep.Register,
      ∃ t≤RawSmallPrep.largeBitClock (d+2) S,∃ stk,
      TrCfg (⟨none,some true,stk⟩:RawSmallPrep.Cfg (d+2)) z ∧
      Ticks (TM1.step (tr RawSmallPrep.machine)) t (packedTape S (RawSmallPrep.input w N C sizes raw)) z ∧
      stk (.guard (RawGuard.guardSlot (.reps .output)))=
        SparseRepresentatives.requestWire ((heads (List.ofFn inc)).map (encodedHead w order)) ∧
      (∀ j,(∀ k,j≠RawSmallPrep.Bank.guard k)→stk j=[]) ∧
      (∀ p∈heads (List.ofFn inc),(encodedHead w order p).map value=Recount.sourceCell (GreedyBox.canonicalOrder order) p) ∧
      (∀ c,∃ p∈inc c,p.1∈B.rows ∧ (∀ i,p.2.1 i∈B.middle i) ∧ p.2.2∈B.last) ∧
      gridBoxCost (fun _=>1) 1 B≤(C:ℚ)*(d+2):=by
  intro w sizes raw S B
  have hh:RawWidth.width (d+2) N C≤w:=le_max_left _ _
  obtain ⟨hw,hN,hm,hpow,_,_,_⟩:=RawWidth.width_fit (d+2) N C (by omega)
  have hT:(2:ℕ)^(RawWidth.width (d+2) N C)≤2^w:=Nat.pow_le_pow_right (by decide) hh
  have hc:raw.length=C:=sourceRaw_count order inc
  obtain ⟨z,t,ht,s,hrel,hRun,hout,hFrame⟩:=RawSmallPrep.encoded_large_bit_time w N (hw.trans_le hh)
    (hN.trans_le hT) raw (by rw [hc];exact hC) (by rw [hc];exact hm.trans_le hT)
    (by rw [hc];exact hpow.trans_le hT) sizes (by rw [hc];exact hlarge)
  have hss:∀ r∈List.ofFn inc,r≠[]:=by intro r hr;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hr;exact hE i
  obtain ⟨B',hB',hcover,hcost⟩:=Algorithm.individualRepresentatives_correct (List.ofFn inc) hss (fun _=>1) 1
    (fun _=>by norm_num) (by norm_num)
  have hBB:B'=B:=Option.some.inj (hB'.symm.trans (headsBox_eq (List.ofFn inc) hss))
  subst B'
  rw [hc] at ht hRun
  change s (.guard (RawGuard.guardSlot (.reps .output)))=SparseRepresentatives.requestWire (SparseRepresentatives.reps raw) at hout
  rw [sourceRaw_heads order inc] at hout
  refine ⟨z,t,ht,s,hrel,hRun,hout,hFrame,?_,?_,?_⟩
  · intro p hp
    obtain ⟨r,hr,hpR⟩:=heads_mem (List.ofFn inc) p hp
    obtain ⟨c,rfl⟩:=List.mem_ofFn.mp hr
    have hOrderLen:∀i,(order i).length≤N:=fun i=>(order_length_card order ho hoNodup i).trans_le (hZ i)
    have hRank:=sourceRanks order ho hR hOrderLen inc
    have hReq:(inc c).map (Recount.sourceCell (GreedyBox.canonicalOrder order)) ∈
      Recount.sourceRequests (GreedyBox.canonicalOrder order) inc:=List.mem_ofFn.mpr ⟨c,rfl⟩
    have hpCell:Recount.sourceCell (GreedyBox.canonicalOrder order) p∈(inc c).map (Recount.sourceCell (GreedyBox.canonicalOrder order)):=
      List.mem_map.mpr ⟨p,hpR,rfl⟩
    have hFit:∀ j∈Recount.sourceCell (GreedyBox.canonicalOrder order) p,j<2^w:=fun j hj=>
      (hRank _ hReq _ hpCell j hj).trans (rank_width d N C)
    exact SparseExpand.decodeBinaryCell w _ hFit
  · intro c;exact hcover _ (List.mem_ofFn.mpr ⟨c,rfl⟩)
  · have hc':gridBoxCost (fun _=>1) 1 B≤(C:ℚ)*(1+(d:ℚ)+1):=by simpa using hcost
    convert hc' using 1
    ring
end SharpSparseBases.Algorithm.Binary.RawLargeSource
