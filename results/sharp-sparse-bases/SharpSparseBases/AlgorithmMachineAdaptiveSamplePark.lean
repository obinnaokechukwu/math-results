module
public import SharpSparseBases.AlgorithmMachineAdaptiveSampleProjection
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SampleOuterLoop
variable {d:ℕ} {X:Type} [DecidableEq X]
abbrev SampleMainPhase d:=MainPhase d (RearmPhase d (LiftGroupPhase d))
abbrev SamplePhase d:=FramedPark.Phase (SampleBank d) (SampleMainPhase d) sampleKeep
noncomputable def sampleMain (d:ℕ):SampleMainPhase d→TM2.Stmt (SampleOuterLoop.Alphabet d (GBank d)) (SampleMainPhase d) Reg:=
  main (rearmMachine (liftedGroup d)) (.run (.run (SampleGroupAttempt.start d))) .queue
noncomputable def sampleMachine (j:SampleBank d↪X) (side:Bool):
    SamplePhase d→TM2.Stmt (Alphabet d X) (SamplePhase d) Register:=
  FramedPark.machine (sampleLayout j side) (sampleMain d) sampleKeep
def sampleStart (d:ℕ):SamplePhase d:=.run .seed
omit [DecidableEq X] in
theorem sample_keep_queue:sampleKeep (d:=d) (.group .queue)=true:=rfl
theorem sample_parking (j:SampleBank d↪X) (side:Bool) (s:Bank d X→List Bool)
    (rad:Fin (d+2)→ℕ) (w N A C:ℕ) (req:List Recount.Request) (res out:List Bool)
    (z:SampleBank d→List Bool) (n L calls:ℕ)
    (hProjection:project (sampleLayout j side) s=initialOwners (d:=d) res (sampleStatic rad w N A C req))
    (hL:Bounded (initialOwners (d:=d) res (sampleStatic rad w N A C req)) L)
    (hCalls:∀p,stackCalls (sampleMain d p)≤calls)
    (hRun:Ticks (TM2.step (sampleMain d)) n ⟨some .seed,none,initialOwners (d:=d) res (sampleStatic rad w N A C req)⟩ ⟨none,none,z⟩)
    (hOut:z (.group .queue)=out) (hRes:z (.params .res)=res)
    (hFrame:∀x,x≠SampleGroupAttempt.Bank.queue→z (.group x)=sampleStatic rad w N A C req x):
    ∃t≤FramedPark.price (SampleBank d) L n calls,
      Ticks (TM2.step (sampleMachine j side)) t
        ⟨some (sampleStart d),none,s⟩
        ⟨none,none,Function.update s (AdaptiveFamilyCompose.candidateKey d X) out⟩:=by
  have hBlank:∀k,sampleKeep k=false→initialOwners (d:=d) res (sampleStatic rad w N A C req) k=[]:=by
    intro k hk
    cases k with
    | params k=>cases k <;> simp_all [initialOwners,sampleKeep,sampleProtected]
    | decode k=>rfl
    | group k=>cases k with
      | source k=>cases k <;> simp_all [initialOwners,sampleStatic,sampleKeep,sampleProtected]
      | queue=>simp [sampleKeep,sampleProtected] at hk
      | _=>rfl
  have hKeep:∀k,sampleKeep k=true→k≠(.group .queue:SampleBank d)→
      z k=initialOwners (d:=d) res (sampleStatic rad w N A C req) k:=by
    intro k hk hn
    cases k with
    | params k=>cases k <;> simp_all [initialOwners,sampleKeep,sampleProtected]
    | decode k=>simp [sampleKeep,sampleProtected] at hk
    | group k=>exact hFrame k (by intro e;apply hn;rw [e])
  exact FramedPark.encoded (sampleLayout j side) (fun _=>rfl) (sampleMain d) sampleKeep .seed s
    (initialOwners (d:=d) res (sampleStatic rad w N A C req)) z none n L calls (.group .queue) out
      hProjection hL hCalls hRun sample_keep_queue hOut hKeep hBlank
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
