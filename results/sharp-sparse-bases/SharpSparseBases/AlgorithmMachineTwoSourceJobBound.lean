module
public import SharpSparseBases.AlgorithmMachineTwoSourceJob
public import SharpSparseBases.AlgorithmMachineTwoSourceClockEndpoint

/-! Actual physical source raw job with its finite clock. The bound is
explicit in source row, prefix and word dimensions plus the literal
factor-packet output size, not a unit-cost coefficient assumption. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoSourceJob
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
variable {N p r:ℕ}
def sourceJobBound (N r p w l:ℕ) (xs:List (TwoPlanList.Kind×ℕ)) (fields:Fin 12→List Bool):ℕ :=
  TwoSourceClock.rowBound N r p w+xs.length*TwoFactorRowsBounds.onePoly w l+5+
    FieldPacketWriter.size (TwoJobPack.actualFields w l xs fields) 12+4

theorem linked_bounded (pair a:Bool) (w l B:ℕ) (pre:Fin p→Fin N) (x y:Fin r→Fin N) (c:Fin r)
    (xs:List (TwoPlanList.Kind×ℕ)) (fields:Fin 12→List Bool) (out:List Bool)
    (hw:B*B+2*B<w) (hf:∀ x∈xs,x.2+l≤B)
    (hSource:∃ t≤TwoSourceClock.rowBound N r p w,Ticks (TM2.step (TwoSourceRow.machine pair)) t
      (TwoSourceRow.sourceInput pair w pre x y c)
      (TwoSourceRow.final pair w (TwoFactorRows.rowsWire w xs))):
    ∃ t≤sourceJobBound N r p w l xs fields,Ticks (TM2.step (machine pair a)) t (input pair w l pre x y c fields out)
      (output pair a w l xs fields out):=by
  obtain ⟨t,ht,h⟩:=hSource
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
  refine ⟨_,?_,ticks_join (ticks_join hu hz) (ticks_one rfl)⟩
  unfold sourceJobBound;omega

theorem first_job_bounded (a:Bool) (w l B:ℕ) (pre:Fin p→Fin N) (v:Fin r→Fin N) (c:Fin r)
    (fields:Fin 12→List Bool) (out:List Bool) (hw:B*B+2*B<w)
    (hf:∀ j,occurrenceCount pre j+l≤B):
    ∃ t≤sourceJobBound N r p w l (TwoFactorRowsBounds.firstInputs (occurrenceCount pre) (columnKindOfRow v c)) fields,Ticks (TM2.step (machine false a)) t (input false w l pre v v c fields out)
      (output false a w l (TwoFactorRowsBounds.firstInputs (occurrenceCount pre) (columnKindOfRow v c)) fields out):=by
  apply linked_bounded false a w l B pre v v c _ fields out hw
  · intro x hx;rw [TwoFactorRowsBounds.firstInputs,List.mem_ofFn] at hx;obtain ⟨j,rfl⟩:=hx;exact hf j
  · exact TwoSourceClock.first_row_bounded w pre v c (fun j=>lt_of_le_of_lt (Nat.le_add_right _ _) (TwoFactorRowsBounds.fits w l (occurrenceCount pre j) B (hf j) hw).1)
theorem pair_job_bounded (a:Bool) (w l B:ℕ) (pre:Fin p→Fin N) (x y:Fin r→Fin N) (c:Fin r)
    (fields:Fin 12→List Bool) (out:List Bool) (hw:B*B+2*B<w)
    (hf:∀ j,occurrenceCount pre j+l≤B):
    ∃ t≤sourceJobBound N r p w l (TwoFactorRowsBounds.pairInputs (occurrenceCount pre) (columnKindOfRow x c) (columnKindOfRow y c)) fields,Ticks (TM2.step (machine true a)) t (input true w l pre x y c fields out)
      (output true a w l (TwoFactorRowsBounds.pairInputs (occurrenceCount pre) (columnKindOfRow x c) (columnKindOfRow y c)) fields out):=by
  apply linked_bounded true a w l B pre x y c _ fields out hw
  · intro x hx;rw [TwoFactorRowsBounds.pairInputs,List.mem_ofFn] at hx;obtain ⟨j,rfl⟩:=hx;exact hf j
  · exact TwoSourceClock.pair_row_bounded w pre x y c (fun j=>lt_of_le_of_lt (Nat.le_add_right _ _) (TwoFactorRowsBounds.fits w l (occurrenceCount pre j) B (hf j) hw).1)
end SharpSparseBases.Algorithm.Binary.TwoSourceJob
