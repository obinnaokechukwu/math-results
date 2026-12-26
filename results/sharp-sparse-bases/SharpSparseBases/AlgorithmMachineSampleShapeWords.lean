module
public import SharpSparseBases.AlgorithmMachineUniformCopy
public import SharpSparseBases.AlgorithmMachinePivotAllFanout
import Mathlib.Tactic
/-! Paid source shape normalization for weighted sampled groups.
Actual forward axis sizes are copied to false unary, decoded positive
lengths and residual count to true unary. No supplied numeric masks. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleShapeWords
open Turing StackLinker CountedStackCompiler ConditionalTM2
variable {d:ℕ}
inductive Field (d:ℕ) | axis (i:Fin (d+2)) | count (i:Fin d) | residual
deriving DecidableEq,Repr,Fintype
instance :Nonempty (Field d):=⟨.residual⟩
inductive Bank (d:ℕ) | src (k:Field d) | out (k:Field d) | saved
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (d:ℕ) (_:Bank d):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase (d:ℕ) | run (i:Fin (Fintype.card (Field d))) (p:UniformCopy.Phase) | done
deriving DecidableEq,Repr,Fintype
instance:Inhabited (Phase d):=⟨.done⟩
abbrev Cfg (d:ℕ):=TM2.Cfg (Alphabet d) (Phase d) Reg
abbrev Stmt (d:ℕ):=TM2.Stmt (Alphabet d) (Phase d) Reg
def bit:Field d→Bool | .axis _=>false | _=>true
def slot (j:Field d):UniformCopy.Bank→Bank d
 | .source=>.src j | .out=>.out j | .saved=>.saved
def layout (j:Field d):Layout UniformCopy.Alphabet (Alphabet d):=
 ⟨⟨slot j,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
noncomputable def atCount (d n:ℕ):Phase d:=if h:n<Fintype.card (Field d) then .run ⟨n,h⟩ .scan else .done
noncomputable def machine:Phase d→Stmt d
 | .run i p=>relocate (layout (PivotAllFanout.destIndex _ i)) (Phase.run i) (fun _=>atCount d (i.val+1)) (UniformCopy.machine (bit (PivotAllFanout.destIndex _ i)) p)
 | .done=>.halt
noncomputable def owners (src:Field d→List Bool) (n:ℕ):Bank d→List Bool
 | .src k=>src k
 | .out k=>if ((PivotAllFanout.destIndex _).symm k).val < n then List.replicate (src k).length (bit k) else []
 | .saved=>[]
noncomputable def input (src:Field d→List Bool):Cfg d:=⟨some (atCount d 0),none,owners src 0⟩
theorem stack_calls (p:Phase d):stackCalls (machine p)≤3:=by
 cases p with
 | run i p=>rw [machine,relocate_calls];exact UniformCopy.stack_calls _ p
 | done=>simp [machine,stackCalls]
theorem step (src:Field d→List Bool) (i:Fin (Fintype.card (Field d))):
    let j:=PivotAllFanout.destIndex (Field d) i
    Ticks (TM2.step machine) (2*(src j).length+3)
      (⟨some (.run i .scan),none,owners src i.val⟩:Cfg d)
      ⟨some (atCount d (i.val+1)),none,owners src (i.val+1)⟩:=by
  intro j
  obtain ⟨z,hZ,hP,hF⟩:=halt_to_next (layout j) (Phase.run i) (fun _=>atCount d (i.val+1))
    (UniformCopy.machine (bit j)) machine (fun _=>rfl) (UniformCopy.encoded (bit j) (src j) [])
    (b:=⟨some (.run i .scan),none,owners src i.val⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id]
      cases k with
      | source=>rfl | saved=>rfl
      | out=>change (if ((PivotAllFanout.destIndex _).symm j).val < i.val then _ else _)=[];simp [j]⟩
  have he:z=owners src (i.val+1):=by
    funext k
    cases k with
    | src k=>
      by_cases hk:k=j
      · subst k;have H:=congrFun hP .source;change List.map id _=_ at H;rw [List.map_id] at H;exact H
      · exact hF _ (by intro a e;cases a <;> first | exact hk (Bank.src.inj e) | cases e)
    | saved=>have H:=congrFun hP .saved;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | out k=>
      by_cases hk:k=j
      · subst k
        have H:=congrFun hP .out;change List.map id _=_ at H;rw [List.map_id,List.append_nil] at H
        change z (.out j)=List.replicate (src j).length (bit j) at H
        simpa [owners,j] using H
      · have H:=hF (.out k) (by intro a e;cases a <;> first | exact hk (Bank.out.inj e) | cases e)
        have hk':((PivotAllFanout.destIndex _).symm k).val≠i.val:=by
          intro e;apply hk;have E:((PivotAllFanout.destIndex _).symm k)=i:=Fin.ext e
          exact ((PivotAllFanout.destIndex _).apply_symm_apply k).symm.trans (congrArg (PivotAllFanout.destIndex _) E)
        have hh:(((PivotAllFanout.destIndex _).symm k).val < i.val+1)=(((PivotAllFanout.destIndex _).symm k).val < i.val):=propext (by omega)
        exact H.trans (by simp only [owners,hh])
  rw [he] at hZ;exact hZ
theorem encoded_from (src:Field d→List Bool) (n L:ℕ) (hn:n≤Fintype.card (Field d)) (hL:∀k,(src k).length≤L):
    ∃t≤(Fintype.card (Field d)-n)*(2*L+3)+1,
      Ticks (TM2.step machine) t (⟨some (atCount d n),none,owners src n⟩:Cfg d)
        ⟨none,none,owners src (Fintype.card (Field d))⟩:=by
  by_cases hp:n<Fintype.card (Field d)
  · let i:Fin (Fintype.card (Field d)):=⟨n,hp⟩
    have hStep:=step src i
    obtain ⟨t,ht,hRest⟩:=encoded_from src (n+1) L (by omega) hL
    refine ⟨2*(src (PivotAllFanout.destIndex _ i)).length+3+t,?_,?_⟩
    · have H:=hL (PivotAllFanout.destIndex _ i)
      have hh:Fintype.card (Field d)-n=Fintype.card (Field d)-(n+1)+1:=by omega
      rw [hh,Nat.add_mul]
      omega
    · rw [show atCount d n=.run i .scan from dite_eq_left hp]
      exact ticks_join hStep hRest
  · have he:n=Fintype.card (Field d):=by omega
    subst n
    refine ⟨1,by simp,?_⟩
    simp [atCount];exact ticks_one rfl
termination_by Fintype.card (Field d)-n
decreasing_by omega
theorem encoded (src:Field d→List Bool) (L:ℕ) (hL:∀k,(src k).length≤L):
    ∃t≤Fintype.card (Field d)*(2*L+3)+1,Ticks (TM2.step machine) t (input src)
      ⟨none,none,owners src (Fintype.card (Field d))⟩ ∧
      ∀k,owners src (Fintype.card (Field d)) (.out k)=List.replicate (src k).length (bit k):=by
  obtain ⟨t,ht,h⟩:=encoded_from src 0 L (Nat.zero_le _) hL
  refine ⟨t,by simpa using ht,h,?_⟩
  intro k
  exact ite_eq_left ((PivotAllFanout.destIndex _).symm k).isLt
end SharpSparseBases.Algorithm.Binary.SampleShapeWords
