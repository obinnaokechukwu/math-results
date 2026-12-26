module
public import SharpSparseBases.AlgorithmMachineTwoTableCandidate
public import SharpSparseBases.AlgorithmMachineTwoCandidatePacket

/-! Source prefix append and exact retained candidate template. Static
owners are independent of the appended rank; only the literal prefix
owner changes. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoCandidateStatic
open TwoTableCandidate TwoTableLoopSource TwoTableJob
variable {N R r p q:ℕ} {Z:Fin 0→Type}

def prefixBank : TwoTableCandidate.Bank := .gen (true,TwoTableBoth.prefixBank)
def tableBank : TwoTableCandidate.Bank := .gen (true,TwoTableBoth.tableBank)
def packetBank : TwoTableCandidate.Bank := .gen (true,TwoTableBoth.outputBank)

theorem ranks_snoc (pre:Fin p→Fin N) (j:Fin N):
    TwoColumnSource.ranks (Fin.snoc pre j)=TwoColumnSource.ranks pre++[j.val]:=by
  unfold TwoColumnSource.ranks
  rw [List.ofFn_succ']
  simp

theorem input_static (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ)
    (pre:Fin p→Fin N) (pre':Fin q→Fin N) (hR:0<R) (hr:0<r)
    (j:TwoTableCandidate.Bank) (hj:j≠prefixBank):
    (input T k B l pre hR hr).stk j=(input T k B l pre' hR hr).stk j:=by
  cases j with
  | weight b=>cases b <;> rfl
  | saved | scratch=>rfl
  | gen j=>
    rcases j with ⟨side,j⟩
    cases side <;> cases j with
    | job j=>
      cases j with
      | table | saved | work | other | index _=>rfl
      | «prefix»=>first | rfl | exact (hj rfl).elim
      | job j=>rfl
    | template j=>
      have h:=j.property
      rcases j with ⟨j,h⟩
      cases j with
      | table | «prefix»=>simp [TwoFrameRearm.kept] at h
      | saved | other | work=>rfl
      | index b=>cases b <;> rfl
      | job j=>
        cases j with
        | inr j=>cases j <;> rfl
        | inl j=>cases j with
          | inl j=>cases j <;> rfl
          | inr j=>cases j with
            | inr j=>rfl
            | inl j=>rcases j with ⟨b,j⟩;cases b <;> cases j <;> rfl
    | od _ | work=>rfl

theorem input_prefix (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ)
    (pre:Fin p→Fin N) (hR:0<R) (hr:0<r):
    (input T k B l pre hR hr).stk prefixBank=prefixWire pre:=rfl

theorem input_table (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ)
    (pre:Fin p→Fin N) (hR:0<R) (hr:0<r):
    (input T k B l pre hR hr).stk tableBank=
      TwoTableRead.tableWire (TwoTableRead.sourceRows T):=rfl

theorem output_table (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ)
    (pre:Fin p→Fin N) (hR:0<R) (hr:0<r):
    (output T k B l pre hR hr).stk tableBank=
      TwoTableRead.tableWire (TwoTableRead.sourceRows T):=
  TwoTableBoth.output_table true false true _ _ _ _ _ _ T pre hR hr

theorem prefix_extend (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ)
    (pre:Fin p→Fin N) (i:Fin N) (hR:0<R) (hr:0<r):
    Function.update (input T k B l pre hR hr).stk prefixBank
      (PrefixRankAppend.wire (TwoColumnSource.ranks pre++[i.val]))=
        (input T k B l (Fin.snoc pre i) hR hr).stk:=by
  funext j;by_cases hj:j=prefixBank
  · subst j;rw [Function.update_self,input_prefix,prefixWire,ranks_snoc]
  · rw [Function.update_of_ne hj,input_static T k B l pre (Fin.snoc pre i) hR hr j hj]
end SharpSparseBases.Algorithm.Binary.TwoCandidateStatic
