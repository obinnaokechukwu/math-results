module
public import SharpSparseBases.AlgorithmMachineTwoTemplateSource

/-! Exact source frame sensitivity to the future-draw count. For each
of the two branches only three literal static words change: unary ell,
unary first cap, binary first query degree. The retained selected
prefix is a distinct owner already committed by PrefixSelect. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTemplateLower
set_option synthInstance.maxSize 10000
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoCandidateCycle TwoCandidateStatic TwoCountJobs
variable {N R r p:ℕ} {Z:Fin 0→Type}
theorem blank_congr_at (g g':TwoTableBoth.Bank→List Bool) (j:TwoTableBoth.Bank) (h:g j=g' j):
    TwoTableCandidate.blank g j=TwoTableCandidate.blank g' j:=
  update_congr_at _ _ _ _ _ (update_congr_at _ _ _ _ _ h)

theorem park_congr_at (g g':TwoTableLoop.Bank→List Bool) (j:TwoTableLoop.Bank) (h:g j=g' j):
    TwoTableBoth.park true g j=TwoTableBoth.park true g' j:=by
  unfold TwoTableBoth.park
  rw [h]

theorem branch_generic (j0:TwoFrameRearm.JobBank→List Bool) (f g:TwoFrameRearm.Scratch→List Bool)
    (q0:LocalOdometer.State 3) (j:TwoTableLoop.Bank)
    (h:∀ q:TwoFrameRearm.Scratch,j=.template q→f q=g q):
    TwoTableLoop.owners j0 f q0 j=TwoTableLoop.owners j0 g q0 j:=by
  cases j with
  | job j=>rfl
  | od j=>rfl
  | work=>rfl
  | template q=>exact h q rfl

theorem branch_congr (b:Bool) (B V l l' k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (j:TwoTableLoop.Bank)
    (h:∀ q:TwoFrameRearm.Scratch,j=.template q→q.val≠qEll ∧ q.val≠qCap ∧ q.val≠qQuery):
    TwoTableBoth.branchIn b B V l k weight T pre hR hr [false] j=
      TwoTableBoth.branchIn b B V l' k weight T pre hR hr [false] j:=by
  apply branch_generic
  intro q e
  obtain ⟨hE,hC,hQ⟩:=h q e
  exact source_equal b B V l l' k weight T pre hR hr q.val hE hC hQ

theorem both_congr (B V l l' k U D:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (b:Bool) (j:TwoTableLoop.Bank)
    (h:∀ q:TwoFrameRearm.Scratch,j=.template q→q.val≠qEll ∧ q.val≠qCap ∧ q.val≠qQuery):
    (TwoTableBoth.input true B V l k U D T pre hR hr).stk (b,j)=
      (TwoTableBoth.input true B V l' k U D T pre hR hr).stk (b,j):=by
  cases b
  · exact park_congr_at _ _ j (branch_congr false B V l l' k U T pre hR hr j h)
  · exact branch_congr true B V l l' k D T pre hR hr j h

theorem candidate_generic (g g':TwoTableBoth.Bank→List Bool) (U D:List Bool) (j:S)
    (h:∀ b q,j.val=.gen (b,q)→g (b,q)=g' (b,q)):
    TwoTableCandidate.owners (TwoTableCandidate.blank g) U D j.val=
      TwoTableCandidate.owners (TwoTableCandidate.blank g') U D j.val:=by
  rcases j with ⟨j,hj⟩
  cases j with
  | weight b=>cases b <;> rfl
  | saved | scratch=>rfl
  | gen q=>
    rcases q with ⟨b,q⟩
    exact blank_congr_at g g' (b,q) (h b q rfl)

theorem template_inner_ne (j:S) (b:Bool) (x:TwoFrameRearm.Scratch)
    (e:j.val=.gen (b,.template x)) (he:∀ b,j≠ellBank b) (hc:∀ b,j≠capBank b) (hq:∀ b,j≠queryBank b):
    x.val≠qEll ∧ x.val≠qCap ∧ x.val≠qQuery:=by
  refine ⟨?_,?_,?_⟩
  · intro f;apply he b
    have eq:x=(⟨qEll,by decide⟩:TwoFrameRearm.Scratch):=Subtype.ext f
    apply Subtype.ext
    exact e.trans (congrArg (fun x=>TwoTableCandidate.Bank.gen (b,TwoTableLoop.Bank.template x)) eq)
  · intro f;apply hc b
    have eq:x=(⟨qCap,by decide⟩:TwoFrameRearm.Scratch):=Subtype.ext f
    apply Subtype.ext
    exact e.trans (congrArg (fun x=>TwoTableCandidate.Bank.gen (b,TwoTableLoop.Bank.template x)) eq)
  · intro f;apply hq b
    have eq:x=(⟨qQuery,by decide⟩:TwoFrameRearm.Scratch):=Subtype.ext f
    apply Subtype.ext
    exact e.trans (congrArg (fun x=>TwoTableCandidate.Bank.gen (b,TwoTableLoop.Bank.template x)) eq)

theorem unaffected (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l l':ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (j:S)
    (he:∀ b,j≠ellBank b) (hc:∀ b,j≠capBank b) (hq:∀ b,j≠queryBank b):
    template T k B l pre hR hr j=template T k B l' pre hR hr j:=by
  apply candidate_generic
  intro b q e
  apply both_congr
  intro x f
  exact template_inner_ne j b x (e.trans (congrArg (fun q=>TwoTableCandidate.Bank.gen (b,q)) f)) he hc hq

end SharpSparseBases.Algorithm.Binary.TwoTemplateLower
