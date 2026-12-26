module
public import WindowTexActualTotalBinaryStoreLaneMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

/-- Two actual pre-move rounds realize the total store, initially at
the marked bottom. This proof includes the empty branches. The second
request is an echo except on a push; abandoned cells are not consulted
as live stack data. -/
theorem texActualTotalStoreLaneTwoRoundsMaterial (blank:Fin 3)
    (v:TexActualTotalStoreLaneMaterial)(stack:List Bool)(op:StoreOp)
    (frame:TexActualTotalStoreLaneFrameMaterial blank v stack):
    let pre:=v.data v.head
    let mid:=texActualTotalStoreLaneRoundMaterial v (texActualTotalStoreFirstLaneActionMaterial blank op pre)
    let final:=texActualTotalStoreLaneRoundMaterial mid (texActualTotalStoreSecondLaneActionMaterial blank op (mid.data mid.head))
    TexActualTotalStoreLaneFrameMaterial blank final (originalVirtualStoreStackNext op stack) ∧
    texActualTotalStoreLaneReplyMaterial blank op pre=originalVirtualStoreLogicalReply op stack := by
  intro pre mid final
  cases op with
  | push b =>
    have midHead:mid.head=v.head+1:=rfl
    have midTape:mid.data=v.data:=texActualTotalStoreLaneEchoDataMaterial v .right
    have finalHead:final.head=v.head+1:=by
      change mid.head+0=v.head+1
      rw [Int.add_zero,midHead]
    have finalTape(z:Int):final.data z=if z=v.head+1 then texActualTotalStoreGlyphMaterial blank b else v.data z:=by
      change (if z=mid.head then texActualTotalStoreGlyphMaterial blank b else mid.data z)=_
      rw [midHead,midTape]
    refine ⟨⟨?_,?_,?_⟩,rfl⟩
    · change final.head=Int.ofNat (b::stack).length
      rw [finalHead,frame.1]
      exact Int.ofNat_add_ofNat stack.length 1
    · have nonneg:0≤v.head:=by rw [frame.1]; exact Int.natCast_nonneg _
      have apart:0≠v.head+1:=by omega
      rw [finalTape,ite_eq_right apart]
      exact frame.2.1
    · intro j bit hit
      change (b::stack)[j]?=some bit at hit
      cases j with
      | zero =>
        have bEq:b=bit:=Option.some.inj (List.getElem?_cons_zero.symm.trans hit)
        have pos:final.head-((0:Nat):Int)=v.head+1:=by rw [finalHead]; simp
        rw [pos,finalTape,ite_eq_left rfl,bEq]
      | succ j =>
        have prior:stack[j]?=some bit:=List.getElem?_cons_succ.symm.trans hit
        have pos:final.head-((j+1:Nat):Int)=v.head-(j:Int):=by rw [finalHead]; omega
        have apart:v.head-(j:Int)≠v.head+1:=by omega
        rw [pos,finalTape,ite_eq_right apart]
        exact frame.2.2 j bit prior
  | test =>
    have midEq:mid=v:=texActualTotalStoreLaneEchoStayMaterial v
    have finalEq:final=mid:=texActualTotalStoreLaneEchoStayMaterial mid
    refine ⟨?_,?_⟩
    · change TexActualTotalStoreLaneFrameMaterial blank final stack
      rw [finalEq,midEq]
      exact frame
    · cases stack with
      | nil =>
        have h:pre=blank:=by change v.data v.head=blank; rw [frame.1]; exact frame.2.1
        change decide (pre≠blank)=false
        rw [h]
        exact decide_eq_false (fun neq => neq rfl)
      | cons b bs =>
        have first:(b::bs)[0]?=some b:=List.getElem?_cons_zero
        have h:pre=texActualTotalStoreGlyphMaterial blank b:=by
          change v.data v.head=_
          have held:=frame.2.2 0 b first
          simpa only [Int.ofNat_zero,Int.sub_zero] using held
        change decide (pre≠blank)=true
        rw [h]
        exact decide_eq_true (texActualTotalStoreGlyphNotBlankMaterial blank b)
  | pop =>
    cases stack with
    | nil =>
      have h:pre=blank:=by change v.data v.head=blank; rw [frame.1]; exact frame.2.1
      have midEq:mid=v:=by
        change texActualTotalStoreLaneRoundMaterial v (blank,if pre=blank then .stay else .left)=v
        rw [ite_eq_left h,←h]
        exact texActualTotalStoreLaneEchoStayMaterial v
      have finalEq:final=mid:=texActualTotalStoreLaneEchoStayMaterial mid
      refine ⟨?_,?_⟩
      · change TexActualTotalStoreLaneFrameMaterial blank final []
        rw [finalEq,midEq]
        exact frame
      · change decide (pre=texActualTotalStoreGlyphMaterial blank true)=false
        rw [h]
        exact decide_eq_false (Ne.symm (texActualTotalStoreGlyphNotBlankMaterial blank true))
    | cons b bs =>
      have first:(b::bs)[0]?=some b:=List.getElem?_cons_zero
      have scan:pre=texActualTotalStoreGlyphMaterial blank b:=by
        change v.data v.head=_
        have held:=frame.2.2 0 b first
        simpa only [Int.ofNat_zero,Int.sub_zero] using held
      have notBottom:pre≠blank:=fun h=>texActualTotalStoreGlyphNotBlankMaterial blank b (scan.symm.trans h)
      have midHead:mid.head=v.head-1:=by
        change v.head+(if pre=blank then Motion.stay else Motion.left).offset=v.head-1
        rw [ite_eq_right notBottom]
        rfl
      have midTape(z:Int):mid.data z=if z=v.head then blank else v.data z:=rfl
      have finalEq:final=mid:=texActualTotalStoreLaneEchoStayMaterial mid
      refine ⟨?_,?_⟩
      · change TexActualTotalStoreLaneFrameMaterial blank final bs
        rw [finalEq]
        refine ⟨?_,?_,?_⟩
        · rw [midHead,frame.1]
          change Int.ofNat (bs.length+1)-1=Int.ofNat bs.length
          have cast:Int.ofNat (bs.length+1)=Int.ofNat bs.length+1:=(Int.ofNat_add_ofNat _ _).symm
          rw [cast]
          omega
        · have positive:0<v.head:=by
            rw [frame.1]
            exact Int.ofNat_lt.mpr (Nat.succ_pos _)
          rw [midTape,ite_eq_right (ne_of_lt positive)]
          exact frame.2.1
        · intro j bit hit
          have prior:(b::bs)[j+1]?=some bit:=List.getElem?_cons_succ.trans hit
          have pos:mid.head-(j:Int)=v.head-((j+1:Nat):Int):=by rw [midHead]; omega
          have apart:v.head-((j+1:Nat):Int)≠v.head:=by omega
          rw [pos,midTape,ite_eq_right apart]
          exact frame.2.2 (j+1) bit prior
      · change decide (pre=texActualTotalStoreGlyphMaterial blank true)=b
        rw [scan]
        exact texActualTotalStoreGlyphDecodeMaterial blank b

end TwoTapes.Physical.Preparation
