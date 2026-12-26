module
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

structure TexActualRootLaneFoldBankMaterial (a b : Nat) where
  count : Nat
  table : Table count a b
  enter : Configuration 2 a b → Configuration count a b
  stop : Fin count

/-- The chosen finite track order fixes every controller row
before execution. Recursive extension appends the current
track after the literal tail controller. -/
def texActualRootLaneFoldBankMaterial {k a b : Nat} (banks : Fin k→Table 13 a b) :
    List (Fin k)→TexActualRootLaneFoldBankMaterial a b
  | []=>⟨2,fun q x y=>⟨q,x,y,.stay,.stay⟩,id,0⟩
  | j::rest=>
    let old:=texActualRootLaneFoldBankMaterial banks rest
    ⟨old.count+13,phaseSpliceTable old.table (banks j) old.stop 0,
      fun c=>phaseSpliceOldCfg 13 (old.enter c),phaseSpliceNewMode old.count 12⟩

/-- Pure measured finite-bank induction. Each local implication
must be justified on its actual attained input configuration.
This proves a single fixed machine run from the initial state;
it does not assume any global future run or endpoint. -/
theorem texActualRootMeasuredLaneFoldMaterial {k a b : Nat}
    (banks : Fin k→Table 13 a b) (I : List (Fin k)→Configuration 2 a b→Prop)
    (c : Configuration 2 a b) (entry : c.state=0)
    (initial : I [] c) (lanes : List (Fin k)) (distinct : lanes.Nodup)
    (limit : Nat) (ownsA ownsB : Int→Prop) (originOwned : ownsA c.headA ∧ ownsB c.headB)
    (next : ∀ (j : Fin k) (done : List (Fin k)) (d : Configuration 2 a b),
      j∉done → d.state=0 → I done d →
      ∃ paid,0<paid ∧ paid≤limit ∧
        TexEpochMeasuredBankCut (banks j) (phaseSpliceView (0:Fin 13) d) paid 12 ownsA ownsB ∧
        I (j::done) (phaseSpliceView (0:Fin 2) (run (banks j) (phaseSpliceView (0:Fin 13) d) paid))) :
    let F:=texActualRootLaneFoldBankMaterial banks lanes
    ∃ paid,paid≤lanes.length*limit ∧
      TexEpochMeasuredBankCut F.table (F.enter c) paid F.stop ownsA ownsB ∧
      I lanes (phaseSpliceView (0:Fin 2) (run F.table (F.enter c) paid)) :=by
  induction lanes with
  | nil =>
    intro F
    refine ⟨0,by simp,⟨?_,?_,?_⟩,?_⟩
    · intro t ht
      exact (Nat.not_lt_zero t ht).elim
    · exact entry
    · intro t ht
      have e : t=0:=by omega
      subst t
      exact originOwned
    · have eq : phaseSpliceView (0:Fin 2) c=c:=by
        cases c
        simp_all [phaseSpliceView]
      rw [show phaseSpliceView (0:Fin 2) (run F.table (F.enter c) 0)=phaseSpliceView (0:Fin 2) c from rfl,eq]
      exact initial
  | cons j rest ih =>
    intro F
    have restDistinct : rest.Nodup:=(List.nodup_cons.mp distinct).2
    have fresh : j∉rest:=(List.nodup_cons.mp distinct).1
    let old:=texActualRootLaneFoldBankMaterial banks rest
    obtain ⟨oldPaid,oldBound,first,oldI⟩:=ih restDistinct
    let x:=run old.table (old.enter c) oldPaid
    let d:=phaseSpliceView (0:Fin 2) x
    have dI : I rest d:=oldI
    obtain ⟨p,pos,bounded,second,after⟩:=next j rest d fresh rfl dI
    have secondCut : TexEpochMeasuredBankCut (banks j) (phaseSpliceView (0:Fin 13) x) p 12 ownsA ownsB:=second
    obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend old.table (banks j) (old.enter c) oldPaid p old.stop 0 12
      ownsA ownsB first secondCut pos
    refine ⟨oldPaid+p,?_,cut,?_⟩
    · rw [List.length_cons,Nat.succ_mul]
      omega
    · have exactRun : run F.table (F.enter c) (oldPaid+p)=phaseSpliceNewCfg old.count (run (banks j) (phaseSpliceView (0:Fin 13) x) p):=last
      rw [exactRun]
      exact after

end TwoTapes.Physical.Preparation
