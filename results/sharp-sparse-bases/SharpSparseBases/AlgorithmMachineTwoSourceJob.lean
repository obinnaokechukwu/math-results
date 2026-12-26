module
public import SharpSparseBases.AlgorithmMachineTwoSourceRow
public import SharpSparseBases.AlgorithmMachineTwoJobPack

/-! A source row/pair is evaluated into the actual raw score job; the
row-kind/count records computed by the source controller are statically
aliased to the factorial job writer, rather than passed as input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoSourceJob
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev Bank:=TwoSourceRow.Bank⊕TwoJobPack.Bank
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | source (p:TwoSourceRow.Phase) | pack (p:TwoJobPack.Phase) | done deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def sourceOut : TwoSourceRow.Bank:=.inr (.inr .out)
def packRaw : TwoJobPack.Bank:=.core .raw
def sourceLayout : Layout TwoSourceRow.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def packSlot (j:TwoJobPack.Bank):Bank:=if j=packRaw then .inl sourceOut else .inr j
def packLayout : Layout TwoJobPack.Alphabet Alphabet:=⟨⟨packSlot,by
  intro a b h
  by_cases ha:a=packRaw <;> by_cases hb:b=packRaw
  · exact ha.trans hb.symm
  · simp [packSlot,ha,hb] at h
  · simp [packSlot,ha,hb] at h
  · simpa [packSlot,ha,hb] using h⟩,fun _=>Equiv.refl Bool⟩
def machine (pair a:Bool):Phase→Stmt
  | .source p=>relocate sourceLayout Phase.source (fun _=>.pack (.core (.read .next))) (TwoSourceRow.machine pair p)
  | .pack p=>relocate packLayout Phase.pack (fun _=>.done) (TwoJobPack.machine a p)
  | .done=>.halt
def owners (s:TwoSourceRow.Bank→List Bool) (j:TwoJobPack.Bank→List Bool):Bank→List Bool
  | .inl k=>s k | .inr k=>j k
def ready (w l:ℕ) (fields:Fin 12→List Bool) (out:List Bool):TwoJobPack.Bank→List Bool:=
  Function.update (TwoJobPack.input w l [] fields out).stk packRaw []
variable {N p r:ℕ}
def input (pair:Bool) (w l:ℕ) (pre:Fin p→Fin N) (x y:Fin r→Fin N) (c:Fin r)
    (fields:Fin 12→List Bool) (out:List Bool):Cfg :=
  ⟨some (.source (.hist .next)),none,owners (TwoSourceRow.sourceInput pair w pre x y c).stk (ready w l fields out)⟩
def output (pair a:Bool) (w l:ℕ) (xs:List (TwoPlanList.Kind×ℕ))
    (fields:Fin 12→List Bool) (out:List Bool):Cfg :=
  ⟨none,none,owners (Function.update (TwoSourceRow.final pair w []).stk sourceOut [])
    (TwoJobPack.output a w l xs fields out).stk⟩
theorem stack_calls (pair a:Bool) (p:Phase):stackCalls (machine pair a p)≤5:=by
  cases p with
  | source p=>rw [machine,relocate_calls];exact TwoSourceRow.stack_calls pair p
  | pack p=>rw [machine,relocate_calls];exact (TwoJobPack.stack_calls a p).trans (by decide)
  | done=>decide +revert
theorem linked (pair a:Bool) (w l B:ℕ) (pre:Fin p→Fin N) (x y:Fin r→Fin N) (c:Fin r)
    (xs:List (TwoPlanList.Kind×ℕ)) (fields:Fin 12→List Bool) (out:List Bool)
    (hw:B*B+2*B<w) (hf:∀ x∈xs,x.2+l≤B)
    (hSource:∃ t,Ticks (TM2.step (TwoSourceRow.machine pair)) t
      (TwoSourceRow.sourceInput pair w pre x y c)
      (TwoSourceRow.final pair w (TwoFactorRows.rowsWire w xs))):
    ∃ t,Ticks (TM2.step (machine pair a)) t (input pair w l pre x y c fields out)
      (output pair a w l xs fields out):=by
  obtain ⟨t,h⟩:=hSource
  have hr:Related sourceLayout Phase.source (fun _=>.pack (.core (.read .next)))
      (TwoSourceRow.sourceInput pair w pre x y c) (input pair w l pre x y c fields out):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((TwoSourceRow.sourceInput pair w pre x y c).stk k).map id=_;simp
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next sourceLayout Phase.source (fun _=>.pack (.core (.read .next)))
    (TwoSourceRow.machine pair) (machine pair a) (fun _=>rfl) h hr
  have hs (j:TwoSourceRow.Bank):u (.inl j)=(TwoSourceRow.final pair w (TwoFactorRows.rowsWire w xs)).stk j:=by
    have h:=congrFun huv j;change (u (.inl j)).map id=_ at h;rw [List.map_id] at h;exact h
  have hp (j:TwoJobPack.Bank):u (.inr j)=ready w l fields out j:=by
    exact huf _ (by intro q e;cases e)
  obtain ⟨n,hn,hP⟩:=TwoJobPack.encoded_job a w l B xs fields out hw hf
  have hrP:Related packLayout Phase.pack (fun _=>.done)
      (TwoJobPack.input w l xs fields out) ⟨some (.pack (.core (.read .next))),none,u⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (u (packSlot j)).map id=_;rw [List.map_id]
    by_cases h:j=packRaw
    · subst j;rw [packSlot,ite_eq_left rfl,hs];rfl
    · rw [packSlot,ite_eq_right h,hp]
      cases j with
      | writer j=>rfl
      | core j=>cases j <;> first | rfl | contradiction
  obtain ⟨z,hz,hzv,hzf⟩:=halt_to_next packLayout Phase.pack (fun _=>.done)
    (TwoJobPack.machine a) (machine pair a) (fun _=>rfl) hP hrP
  have hget (j:TwoJobPack.Bank):z (packSlot j)=(TwoJobPack.output a w l xs fields out).stk j:=by
    have h:=congrFun hzv j;change (z (packSlot j)).map id=_ at h;rw [List.map_id] at h;exact h
  have he:z=(output pair a w l xs fields out).stk:=by
    funext j
    cases j with
    | inr j=>
      by_cases h:j=packRaw
      · subst j
        have H:=hzf (.inr packRaw) (by
          intro q;change Sum.inr packRaw≠packSlot q
          by_cases hq:q=packRaw
          · rw [packSlot,ite_eq_left hq];intro e;cases e
          · rw [packSlot,ite_eq_right hq];intro e;exact hq (Sum.inr.inj e).symm)
        change z (.inr packRaw)=u (.inr packRaw) at H
        rw [H,hp];rfl
      · have h':=hget j;rw [packSlot,ite_eq_right h] at h';exact h'
    | inl j=>
      by_cases h:j=sourceOut
      · subst j;have h':=hget packRaw;rw [packSlot,ite_eq_left rfl] at h';exact h'
      · have H:=hzf (.inl j) (by
          intro q;change Sum.inl j≠packSlot q
          by_cases hq:q=packRaw
          · rw [packSlot,ite_eq_left hq];intro e;exact h (Sum.inl.inj e)
          · rw [packSlot,ite_eq_right hq];intro e;cases e)
        change z (.inl j)=u (.inl j) at H
        rw [H,hs]
        change (TwoSourceRow.final pair w (TwoFactorRows.rowsWire w xs)).stk j=
          Function.update (TwoSourceRow.final pair w []).stk sourceOut [] j
        rw [Function.update_of_ne h]
        cases j with
        | inl j=>rfl
        | inr j=>cases j with
          | inl j=>rcases j with ⟨b,j⟩;cases b <;> rfl
          | inr j=>cases j <;> first | rfl | contradiction
  subst z
  exact ⟨_,ticks_join (ticks_join hu hz) (ticks_one rfl)⟩

theorem first_job (a:Bool) (w l B:ℕ) (pre:Fin p→Fin N) (v:Fin r→Fin N) (c:Fin r)
    (fields:Fin 12→List Bool) (out:List Bool) (hw:B*B+2*B<w)
    (hf:∀ j,occurrenceCount pre j+l≤B):
    ∃ t,Ticks (TM2.step (machine false a)) t (input false w l pre v v c fields out)
      (output false a w l (TwoFactorRowsBounds.firstInputs (occurrenceCount pre) (columnKindOfRow v c)) fields out):=by
  apply linked false a w l B pre v v c _ fields out hw
  · intro x hx;rw [TwoFactorRowsBounds.firstInputs,List.mem_ofFn] at hx;obtain ⟨j,rfl⟩:=hx;exact hf j
  · exact TwoSourceRow.first_row w pre v c (fun j=>lt_of_le_of_lt (Nat.le_add_right _ _) (TwoFactorRowsBounds.fits w l (occurrenceCount pre j) B (hf j) hw).1)
theorem pair_job (a:Bool) (w l B:ℕ) (pre:Fin p→Fin N) (x y:Fin r→Fin N) (c:Fin r)
    (fields:Fin 12→List Bool) (out:List Bool) (hw:B*B+2*B<w)
    (hf:∀ j,occurrenceCount pre j+l≤B):
    ∃ t,Ticks (TM2.step (machine true a)) t (input true w l pre x y c fields out)
      (output true a w l (TwoFactorRowsBounds.pairInputs (occurrenceCount pre) (columnKindOfRow x c) (columnKindOfRow y c)) fields out):=by
  apply linked true a w l B pre x y c _ fields out hw
  · intro x hx;rw [TwoFactorRowsBounds.pairInputs,List.mem_ofFn] at hx;obtain ⟨j,rfl⟩:=hx;exact hf j
  · exact TwoSourceRow.pair_row w pre x y c (fun j=>lt_of_le_of_lt (Nat.le_add_right _ _) (TwoFactorRowsBounds.fits w l (occurrenceCount pre j) B (hf j) hw).1)
end SharpSparseBases.Algorithm.Binary.TwoSourceJob
