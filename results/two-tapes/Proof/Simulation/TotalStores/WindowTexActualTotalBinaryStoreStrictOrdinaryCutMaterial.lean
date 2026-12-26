module
public import WindowTexActualTotalBinaryStoreStrictOrdinaryPortMaterial
public import WindowTexActualTotalBinaryStorePhysicalMeasuredUpperMaterial
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Cast.Order.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

/-- The same actual first reply cut has an ordinary staged decoder
run of exactly its observed paid length, preserving every physical
work action. All strictly earlier ordinary prefixes have ordinal
strictly less than the requested cut. -/
theorem texActualTotalStoreStrictOrdinaryCutMaterial {p:Nat}{Q Cmd Sym Reply:Type}
    (M:TrailingMachine p Q Cmd Sym Reply)(strict:TexActualTotalStoreStrictPortMaterial M)
    (commands:Nat→Cmd)(coins:CoinTable)(cut fuel:Nat)
    {s finish:TrailingState p Q Sym Cmd}{rows:List (TrailingReport p Cmd Reply)}
    (aligned:s.cursor=s.work.header.ordinal)
    (actual:runTrailingToReply M (fun n=>some (commands n)) coins cut fuel s=some (finish,rows)):
    let O:=texActualTotalStoreOrdinaryMachineMaterial M
    decode O (fun n=>some (commands n)) coins rows.length s.work=some (finish.work,rows.map TrailingReport.reply) ∧
    rows.length≤fuel ∧ finish.work.header.ordinal=cut ∧
    (∀ t<rows.length,∀ here out,decode O (fun n=>some (commands n)) coins t s.work=some (here,out) →
      here.header.ordinal<cut) := by
  let O:=texActualTotalStoreOrdinaryMachineMaterial M
  change decode O (fun n=>some (commands n)) coins rows.length s.work=some (finish.work,rows.map TrailingReport.reply) ∧ _
  induction fuel generalizing s finish rows with
  | zero=>
    by_cases hit:s.work.header.ordinal=cut
    · have eq:some (s,[])=some (finish,rows):=by simpa [runTrailingToReply,hit] using actual
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj eq)
      exact ⟨rfl,Nat.le_refl _,hit,by intro t h; change t<0 at h; exact False.elim (Nat.not_lt_zero t h)⟩
    · simp [runTrailingToReply,hit] at actual
  | succ fuel ih=>
    by_cases hit:s.work.header.ordinal=cut
    · have eq:some (s,[])=some (finish,rows):=by simpa [runTrailingToReply,hit] using actual
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj eq)
      exact ⟨rfl,Nat.zero_le _,hit,by intro t h; change t<0 at h; exact False.elim (Nat.not_lt_zero t h)⟩
    · by_cases before:s.work.header.ordinal<cut
      · cases step:trailingStep M (fun n=>some (commands n)) coins s with
        | none=>simp [runTrailingToReply,hit,before,step] at actual
        | some pair=>
          obtain ⟨next,row⟩:=pair
          cases tail:runTrailingToReply M (fun n=>some (commands n)) coins cut fuel next with
          | none=>simp [runTrailingToReply,hit,before,step,tail] at actual
          | some pair=>
            obtain ⟨done,rest⟩:=pair
            have eq:some (done,row::rest)=some (finish,rows):=by simpa [runTrailingToReply,hit,before,step,tail] using actual
            obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj eq)
            obtain ⟨ordinary,nextAlign⟩:=texActualTotalStoreStrictOrdinaryTickMaterial M strict commands coins aligned step
            change decodeStep O (fun n=>some (commands n)) coins s.work=some (next.work,row.reply) at ordinary
            obtain ⟨replay,clock,atCut,proper⟩:=ih nextAlign tail
            refine ⟨?_,Nat.succ_le_succ clock,atCut,?_⟩
            · change decode O (fun n=>some (commands n)) coins (rest.length+1) s.work=
                some (done.work,row.reply::rest.map TrailingReport.reply)
              simp [decode,ordinary,replay]
            · intro t ht here out prefixRun
              change decode O (fun n=>some (commands n)) coins t s.work=some (here,out) at prefixRun
              cases t with
              | zero=>
                change some (s.work,[])=some (here,out) at prefixRun
                have same:=(Prod.mk.inj (Option.some.inj prefixRun)).1
                rw [←same]
                exact before
              | succ t=>
                have shorter:t<rest.length:=by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using ht
                cases tailRun:decode O (fun n=>some (commands n)) coins t next.work with
                | none=>simp [decode,ordinary,tailRun] at prefixRun
                | some pair=>
                  obtain ⟨mid,more⟩:=pair
                  have same:some (mid,row.reply::more)=some (here,out):=by
                    simpa [decode,ordinary,tailRun] using prefixRun
                  have atHere:=(Prod.mk.inj (Option.some.inj same)).1
                  rw [←atHere]
                  exact proper t shorter mid more tailRun
      · simp [runTrailingToReply,hit,before] at actual

end TwoTapes.Physical.Preparation
